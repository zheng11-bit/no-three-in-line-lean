import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteExtBand2SubstAndFinal

/-!
# Concrete `I_glo` Band-1 Block ODE, Band-1 Line-Cell Open Tracking & Open-Restricted Cell Jumps (`ConcreteGloBand1LineTrack`)

Completes the Band-1 and jump-cap foundation for **Step 3 (`I_glo`)** directly on
`markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`
(ZERO `sorry`, ZERO `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Concrete Band-1 Block ODE Failure Rule (`ruleGloBand1ODE`) & First-Failure Tail**:
   - Tracks all canonical Band-1 intercept blocks `(d, b)` (`b ∈ [-2 R0 M_dir - 2, 2 R0 M_dir + 2]`)
     simultaneously across `B^{(0)}, B^{(1)}, B^{(≤ 1)}`, directly discharging the first-failure tail
     via `ConcreteSiteSurvival.concretePaperSpecFull_band1_ode_all_occupancies_tail_noTargetRule`!
2. **Open-Set-Restricted One-Step Jump Cap & 3-Band Geometric Deletion Bound on 2D Cells**:
   - `maxOpenBand1LineInterCard` & `stepFromCoins_stateLabeledOpenSet_card_diff_le_open`: tightens
     `stepFromCoins_stateLabeledOpenSet_card_diff_le` from `max_l |l ∩ A|` to `max_l |l ∩ (st.openSet ∩ A)|`,
     reducing the 2D cell normalized jump cap by `qSl` (from `O(n^{2 - 0.96 ε₀})` down to `O(n^{1 + η₁})`)!
   - `card_cellOpen_geomBlocked_le_threeBand`: deterministic 3-band decomposition of
     `|(st.openSet ∩ A) ∩ geometricBlocked st.placed w|` into Band-1 lines through `w`, Band-2 lines
     through `w`, and `|band3KillerSet spec st w ∩ (st.openSet ∩ A)|`!
3. **Band-1 Corner-Grazing Line-Cell Packing Tail (`concretePaperSpecFull_band1LineCornerGrazing_tail`)**:
   - Proves `band3KillerSet_inter_band1Line_empty`: Band-3 killers never lie on a Band-1 line (`rInf ≤ R0 < RB2`),
     giving ZERO collinear Band-3 overlap (`p_col_max = 0`) and a super-polynomial `(1/4)^s` packing tail
     via `concretePaperSpecFull_mixed_packing_tail_sharp` that absorbs cleanly into
     `((5 / 10000) * certEpsDir / n) * concreteQRef k c`!
4. **Substantial Band-1 Line-Cell `(D - 1)`-Direction Frozen Metzler-Doob Tracking (`frozenOtherOpen`)**:
   - Tracks `otherStateLabeledOpenSet` over the `(D - 1)` directions `d' ≠ l.dirIdx`, frozen at
     `band1LineClosedRule l` (`st.lineState l = 2`), with ZERO `(1 + h_bar)^j` rescaling!
   - Exact algebraic cancellation (`frozenOtherOpen_oneStep_drift_le`): on `st.lineState l = 0` sums the
     `extSig false` and `extSig true` drifts; on `st.lineState l = 1` adds `+rC d₀ * X_j` from the
     closure-indicator freeze, cancelling `-rC d₀ * X_j` identically and reducing directly to
     `ConcreteGloExtClosure.concretePaperSpecFull_oneStep_normDrift_err_le_signed`!
   - Discharges **`concretePaperSpecFull_band1LineOpenTrack_firstFailure_tail`** completely!
-/

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace

/-! ### 1. Band-1 Block ODE Failure Rule (`ruleGloBand1ODE`) & First-Failure Tail -/

/-- Canonical finite index set of all Band-1 intercept blocks `(d, b)` that can meet `[0, 1)²`. -/
abbrev Band1BlockIdx (R0 M_dir : ℕ) :=
  PaperBand1DirIdx R0 × { b : ℤ // b ∈ Finset.Icc (-(2 * (R0 : ℤ) * (M_dir : ℤ) + 2))
    (2 * (R0 : ℤ) * (M_dir : ℤ) + 2) }

/-- Explicit deterministic ODE error threshold `2 * err` for `ruleGloBand1ODE` at fluctuation parameter `a`. -/
noncomputable def band1ODETol (R0 n : ℕ) (a : ℝ) : ℝ :=
  let N := Nat.floor (certMass * (n : ℝ))
  let mMax : ℝ := ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ)
  let c : ℝ := (45 / 100 : ℝ) * certEpsDir
  let L : ℝ := certMaxStageRate
  let Q : ℝ := (2 * L / c) / (n : ℝ)
  let E_eul : ℝ := mMax * (N : ℝ) * (2 * (L / (n : ℝ)) ^ 2 / c)
  2 * ((2 * a + E_eul) * Real.exp ((N : ℝ) * (2 * Q)))

/-- Prefix-adapted Band-1 block occupancy ODE tracking failure rule: fires at `k ≤ N` whenever
    any canonical Band-1 intercept block `(d, b)` deviates in `B^{(0)}`, `B^{(≤ 1)}`, or `B^{(1)}`
    beyond `band1ODETol R0 n a`. -/
def ruleGloBand1ODE (n R0 M_dir : ℕ) (a : ℝ) :
    FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))) :=
  fun k pref =>
    let st := pref (Fin.last k.1)
    ∃ r : Band1BlockIdx R0 M_dir,
      let blk := paperBand1Block n R0 M_dir r.1 r.2.1
      let m : ℝ := (blk.card : ℝ)
      let Λk := band1CumLoadStep M_dir n k.1 r.1.1 r.2.1
      let uk := band1ParamOfLoad Λk
      let zCnt : ℝ := ((blk.filter (fun l => st.lineState l = 0)).card : ℝ)
      let oCnt : ℝ := ((blk.filter (fun l => (st.lineState l).1 < 2)).card : ℝ)
      let oneCnt : ℝ := ((blk.filter (fun l => st.lineState l = 1)).card : ℝ)
      band1ODETol R0 n a < |zCnt - m * beta0Of uk| ∨
      band1ODETol R0 n a < |oCnt - m * betaTotOf uk| ∨
      band1ODETol R0 n a < |oneCnt - m * beta1Of uk|

/-- **DISCHARGED BAND-1 ODE FIRST-FAILURE TAIL (`concretePaperSpecFull_band1ODE_firstFailure_tail`)**:
    Whenever `rStop` covers `ruleGloOpenLower` and `ruleGloBand1Slack`, discharges the exact
    first-failure tail of `ruleGloBand1ODE` directly via
    `ConcreteSiteSurvival.concretePaperSpecFull_band1_ode_all_occupancies_tail_noTargetRule`! -/
theorem concretePaperSpecFull_band1ODE_firstFailure_tail
    {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (RB2 : ℕ)
    (C0 uMax eta1 : ℝ)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hNPos : 0 < Nat.floor (certMass * (n : ℝ)))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    (hCoversEmpty : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref →
        ¬ ruleGloOpenLower (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
            concreteEmptyThresh k pref)
    (hCoversSlack : ∀ (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (pref),
      ¬ rStop k pref →
        ¬ ruleGloBand1Slack (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) k pref)
    {a : ℝ} (ha : 0 < a) :
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let mMax : ℝ := ((4 * R0 + 1 : ℕ) : ℝ) * (n : ℝ)
    let c : ℝ := (45 / 100 : ℝ) * certEpsDir
    let L : ℝ := certMaxStageRate
    let Q : ℝ := (2 * L / c) / (n : ℝ)
    let V : ℝ := (N : ℝ) * mMax * Q
    μ.probOf (fun ω => prefixStop (ruleGloBand1ODE n R0 M_dir a) ω ≤ N ∧
        prefixStop (ruleGloBand1ODE n R0 M_dir a) ω ≤ prefixStop rStop ω) ≤
      4 * (Fintype.card (Band1BlockIdx R0 M_dir) : ℝ) * Real.exp (-(a ^ 2 / (2 * (V + a / 3)))) := by
  intro N spec μ mMax c L Q V
  have hBase := concretePaperSpecFull_band1_ode_all_occupancies_tail_noTargetRule
    hn hM hDiv80k RB2 C0 uMax eta1 hDirCap hMSize hnSize hNPos rStop
    (fun r : Band1BlockIdx R0 M_dir => (r.1, r.2.1)) ha
  dsimp only at hBase
  let rGlo := orFailureRule (ruleGloOpenLower spec concreteEmptyThresh)
    (orFailureRule (ruleGloBand1Slack spec) rStop)
  have hStopEq : ∀ ω, prefixStop rGlo ω = prefixStop rStop ω := fun ω => by
    have hSub : ∀ (k : Fin (N + 1)) (pref), rGlo k pref ↔ rStop k pref := fun k pref => by
      constructor
      · rintro (hE | hS | hR)
        · by_contra hNR; exact hCoversEmpty k pref hNR hE
        · by_contra hNR; exact hCoversSlack k pref hNR hS
        · exact hR
      · exact fun hR => Or.inr (Or.inr hR)
    have hEqBad : (fun j => rGlo j (pathPrefix ω j)) = (fun j => rStop j (pathPrefix ω j)) :=
      funext fun j => propext (hSub j (pathPrefix ω j))
    unfold prefixStop; rw [hEqBad]
  refine le_trans (μ.probOf_mono ?_) hBase
  rintro ω ⟨hLeN, hLeStop⟩
  let k0 := prefixStop (ruleGloBand1ODE n R0 M_dir a) ω
  have hF : ruleGloBand1ODE n R0 M_dir a ⟨k0, Nat.lt_succ_of_le hLeN⟩
      (pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩) :=
    ((firstFailure_eq_iff (fun j => ruleGloBand1ODE n R0 M_dir a j (pathPrefix ω j))
      ⟨k0, Nat.lt_succ_of_le hLeN⟩).mp rfl).1
  have hPt : pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ (Fin.last k0) = ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ := by
    unfold pathPrefix; congr 1
  unfold ruleGloBand1ODE at hF
  rw [hPt] at hF
  rcases hF with ⟨r, hDisj⟩
  refine ⟨r, k0, hLeN, by rw [hStopEq ω]; exact hLeStop, ?_⟩
  have hK0Le : k0 ≤ N := hLeN
  have hZ : band1BlockZeroCount (paperBand1Block n R0 M_dir r.1 r.2.1) k0 ω =
      (((paperBand1Block n R0 M_dir r.1 r.2.1).filter
        (fun l => (ω ⟨k0, Nat.lt_succ_of_le hLeN⟩).lineState l = 0)).card : ℝ) := by
    unfold band1BlockZeroCount; simp only [hK0Le, ↓reduceDIte]
  have hO : band1BlockOpenCount (paperBand1Block n R0 M_dir r.1 r.2.1) k0 ω =
      (((paperBand1Block n R0 M_dir r.1 r.2.1).filter
        (fun l => ((ω ⟨k0, Nat.lt_succ_of_le hLeN⟩).lineState l).1 < 2)).card : ℝ) := by
    unfold band1BlockOpenCount; simp only [hK0Le, ↓reduceDIte]
  have h1 : band1BlockOneCount (paperBand1Block n R0 M_dir r.1 r.2.1) k0 ω =
      (((paperBand1Block n R0 M_dir r.1 r.2.1).filter
        (fun l => (ω ⟨k0, Nat.lt_succ_of_le hLeN⟩).lineState l = 1)).card : ℝ) := by
    unfold band1BlockOneCount; simp only [hK0Le, ↓reduceDIte]
  rw [hZ, hO, h1]
  exact hDisj

/-! ### 2. Open-Set-Restricted One-Step Jump Cap & 3-Band Geometric Deletion Bound on 2D Cells -/

/-- Maximum number of CURRENT OPEN sites of `A` lying on any single Band-1 line (`≤ maxBand1LineInterCard A`,
    and on 2D cells `O(n * qSl)` instead of `O(n)`!). -/
noncomputable def maxOpenBand1LineInterCard {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n)) : ℕ :=
  (Finset.univ : Finset (PaperBand1LineIdx n R0)).sup fun l =>
    (latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ A)).card

lemma card_line_inter_openSet_le_maxOpen {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0)) (A : Finset (Fin n × Fin n))
    (l : PaperBand1LineIdx n R0) :
    (latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ A)).card ≤
      maxOpenBand1LineInterCard st A :=
  Finset.le_sup (f := fun l : PaperBand1LineIdx n R0 =>
    (latticeLinePts l.dir l.toLatticeIntercept ∩ (st.openSet ∩ A)).card) (Finset.mem_univ l)

/-- **OPEN-SET-RESTRICTED FOUR-WAY ONE-STEP JUMP BOUND ON `stepFromCoins`**:
    Tightens `stepFromCoins_stateLabeledOpenSet_card_diff_le` from `maxBand1LineInterCard A` to
    `maxOpenBand1LineInterCard st A` (saving a full `qSl` factor on 2D cells!). -/
theorem stepFromCoins_stateLabeledOpenSet_card_diff_le_open {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (w : Fin n × Fin n)
    (virtCoins : PaperBand1LineIdx n R0 → Bool)
    (thinCoins : (Fin n × Fin n) → Bool)
    (A : Finset (Fin n × Fin n)) (σ : Band1StateSig R0) :
    let linePts := fun l : PaperBand1LineIdx n R0 => latticeLinePts l.dir l.toLatticeIntercept
    let next := stepFromCoins linePts st w virtCoins thinCoins
    |((stateLabeledOpenSet next A σ).card : ℝ) - ((stateLabeledOpenSet st A σ).card : ℝ)| ≤
      (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) +
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxOpenBand1LineInterCard st A : ℝ)) +
      (maxOpenBand1LineInterCard st A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins +
      bernHitCount (st.openSet ∩ A) thinCoins := by
  intro linePts next
  let E_geom : Finset (Fin n × Fin n) := (st.openSet ∩ A) ∩ geometricBlocked st.placed w
  let E_realB1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
      linePts (band1LineOfPtDir d w) ∩ (st.openSet ∩ A)
  let E_virt : Finset (Fin n × Fin n) :=
    ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).biUnion fun l =>
      linePts l ∩ (st.openSet ∩ A)
  let E_thin : Finset (Fin n × Fin n) :=
    (st.openSet ∩ A).filter (fun v => thinCoins v = true)
  have hSub :
      (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
      (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ) ⊆
      E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin := by
    intro v hv
    have hvOpenA : v ∈ st.openSet ∩ A := by
      rcases Finset.mem_union.mp hv with h1 | h2
      · have hMem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        rcases Finset.mem_inter.mp hMem with ⟨hvNextOpen, hvA⟩
        have hvStOpen : v ∈ st.openSet := by
          change v ∈ (stepFromCoins linePts st w virtCoins thinCoins).openSet at hvNextOpen
          unfold stepFromCoins at hvNextOpen
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvNextOpen).1).1
        exact Finset.mem_inter.mpr ⟨hvStOpen, hvA⟩
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvOpenA).2
    by_contra hNotIn
    have hNotGeom : v ∉ geometricBlocked st.placed w := fun hG =>
      hNotIn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hvOpenA, hG⟩))))
    have hNotReal : ∀ l : PaperBand1LineIdx n R0, ¬ (w ∈ linePts l ∧ v ∈ linePts l) := by
      intro l ⟨hwl, hvl⟩
      apply hNotIn
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      have hlEq : l = band1LineOfPtDir l.dirIdx w :=
        (mem_latticeLinePts_iff_eq_band1LineOfPtDir l w).mp hwl
      refine Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_univ _, ?_⟩
      rw [← hlEq]
      exact Finset.mem_inter.mpr ⟨hvl, hvOpenA⟩
    have hNotVirt : ∀ l : PaperBand1LineIdx n R0, ¬ (virtCoins l = true ∧ v ∈ linePts l) := by
      intro l ⟨hvC, hvl⟩
      apply hNotIn
      apply Finset.mem_union_left; apply Finset.mem_union_right
      have hlMeet : l ∈ band1LinesMeeting (R0 := R0) A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨v, Finset.mem_inter.mpr ⟨hvl, hvA⟩⟩⟩
      refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨hlMeet, hvC⟩,
        Finset.mem_inter.mpr ⟨hvl, hvOpenA⟩⟩
    have hNotThin : thinCoins v = false := by
      cases ht : thinCoins v
      · rfl
      · exfalso
        exact hNotIn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvOpenA, ht⟩))
    have hvNextOpen : v ∈ next.openSet := by
      change v ∈ (stepFromCoins linePts st w virtCoins thinCoins).openSet
      unfold stepFromCoins; dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hvOpenA).1, ?_⟩, hNotThin⟩
      intro hDel
      rcases Finset.mem_union.mp hDel with hGR | hV
      · rcases Finset.mem_union.mp hGR with hG | hR
        · exact hNotGeom hG
        · rcases Finset.mem_biUnion.mp hR with ⟨l, _, hMem⟩
          by_cases hCond : w ∈ linePts l ∧ st.lineState l = 1
          · rw [ite_eq_left_iff.mpr (fun h => absurd hCond h)] at hMem
            exact hNotReal l ⟨hCond.1, hMem⟩
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hCond)] at hMem
            exact Finset.notMem_empty v hMem
      · rcases Finset.mem_biUnion.mp hV with ⟨l, _, hMem⟩
        by_cases hCond : ((st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true) ∧
            (if (st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true then
              bumpLineState (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l)
             else if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2
        · rw [ite_eq_left_iff.mpr (fun h => absurd hCond h)] at hMem
          exact hNotVirt l ⟨hCond.1.2.2, hMem⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hCond)] at hMem
          exact Finset.notMem_empty v hMem
    have hSigEq : siteStateSig next v = siteStateSig st v := by
      funext d
      unfold siteStateSig
      have hvL : v ∈ linePts (band1LineOfPtDir d v) := mem_latticeLinePts_band1LineOfPtDir d v
      have hwNL : w ∉ linePts (band1LineOfPtDir d v) := fun hw => hNotReal _ ⟨hw, hvL⟩
      have hvcF : virtCoins (band1LineOfPtDir d v) = false := by
        cases hvc : virtCoins (band1LineOfPtDir d v)
        · rfl
        · exact (hNotVirt _ ⟨hvc, hvL⟩).elim
      have hLsEq : next.lineState (band1LineOfPtDir d v) = st.lineState (band1LineOfPtDir d v) := by
        change (stepFromCoins linePts st w virtCoins thinCoins).lineState (band1LineOfPtDir d v) = _
        unfold stepFromCoins; dsimp only
        simp [hwNL, hvcF]
      rw [hLsEq]
    have hIff : v ∈ stateLabeledOpenSet next A σ ↔ v ∈ stateLabeledOpenSet st A σ := by
      unfold stateLabeledOpenSet
      simp only [Finset.mem_filter, Finset.mem_inter, hvNextOpen, (Finset.mem_inter.mp hvOpenA).1,
        hvA, true_and, hSigEq]
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 (hIff.mp (Finset.mem_sdiff.mp h1).1)
    · exact (Finset.mem_sdiff.mp h2).2 (hIff.mpr (Finset.mem_sdiff.mp h2).1)
  have hDiffLe : |((stateLabeledOpenSet next A σ).card : ℝ) - ((stateLabeledOpenSet st A σ).card : ℝ)| ≤
      (((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
        (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)).card : ℝ) := by
    have h1 : (stateLabeledOpenSet next A σ).card ≤ (stateLabeledOpenSet st A σ).card +
        (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ).card := by
      have hSub1 : stateLabeledOpenSet next A σ ⊆ stateLabeledOpenSet st A σ ∪
          (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) := fun x hx => by
        by_cases h : x ∈ stateLabeledOpenSet st A σ
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact le_trans (Finset.card_le_card hSub1) (Finset.card_union_le _ _)
    have h2 : (stateLabeledOpenSet st A σ).card ≤ (stateLabeledOpenSet next A σ).card +
        (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ).card := by
      have hSub2 : stateLabeledOpenSet st A σ ⊆ stateLabeledOpenSet next A σ ∪
          (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ) := fun x hx => by
        by_cases h : x ∈ stateLabeledOpenSet next A σ
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact le_trans (Finset.card_le_card hSub2) (Finset.card_union_le _ _)
    have hDisj : Disjoint (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ)
        (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hCardU : ((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
        (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)).card =
        (stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ).card +
        (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ).card := Finset.card_union_of_disjoint hDisj
    rw [hCardU, Nat.cast_add, abs_le]
    have h1R : ((stateLabeledOpenSet next A σ).card : ℝ) ≤ ((stateLabeledOpenSet st A σ).card : ℝ) +
        ((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ).card : ℝ) := by exact_mod_cast h1
    have h2R : ((stateLabeledOpenSet st A σ).card : ℝ) ≤ ((stateLabeledOpenSet next A σ).card : ℝ) +
        ((stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ).card : ℝ) := by exact_mod_cast h2
    have hNN1 : (0 : ℝ) ≤ ((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ).card : ℝ) := Nat.cast_nonneg _
    have hNN2 : (0 : ℝ) ≤ ((stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ).card : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith only [h1R, h2R, hNN1, hNN2]
  have hU1 : (E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin).card ≤
      E_geom.card + E_realB1.card + E_virt.card + E_thin.card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  have hRealBd : E_realB1.card ≤ Fintype.card (PaperBand1DirIdx R0) * maxOpenBand1LineInterCard st A := by
    calc E_realB1.card ≤ ∑ d : PaperBand1DirIdx R0, (linePts (band1LineOfPtDir d w) ∩ (st.openSet ∩ A)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx R0, maxOpenBand1LineInterCard st A :=
          Finset.sum_le_sum fun d _ => card_line_inter_openSet_le_maxOpen st A _
      _ = Fintype.card (PaperBand1DirIdx R0) * maxOpenBand1LineInterCard st A := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hVirtBd : (E_virt.card : ℝ) ≤
      (maxOpenBand1LineInterCard st A : ℝ) * bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins := by
    have hNat : E_virt.card ≤
        ((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).card *
          maxOpenBand1LineInterCard st A := by
      calc E_virt.card ≤ ∑ l ∈ (band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true),
            (linePts l ∩ (st.openSet ∩ A)).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ (band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true),
            maxOpenBand1LineInterCard st A := Finset.sum_le_sum fun l _ => card_line_inter_openSet_le_maxOpen st A l
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have hBern : bernHitCount (band1LinesMeeting (R0 := R0) A) virtCoins =
        (((band1LinesMeeting (R0 := R0) A).filter (fun l => virtCoins l = true)).card : ℝ) := by
      unfold bernHitCount bitReal
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hBern, mul_comm]; exact_mod_cast hNat
  have hThinEq : (E_thin.card : ℝ) = bernHitCount (st.openSet ∩ A) thinCoins := by
    unfold bernHitCount bitReal; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSubR : (((stateLabeledOpenSet next A σ \ stateLabeledOpenSet st A σ) ∪
      (stateLabeledOpenSet st A σ \ stateLabeledOpenSet next A σ)).card : ℝ) ≤
      (E_geom.card : ℝ) + (E_realB1.card : ℝ) + (E_virt.card : ℝ) + (E_thin.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hSub) hU1
  have hRealR : (E_realB1.card : ℝ) ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (maxOpenBand1LineInterCard st A : ℝ) := by
    exact_mod_cast hRealBd
  linarith only [hDiffLe, hSubR, hRealR, hVirtBd, hThinEq]

private lemma mem_band1CloseSet_iff {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v : Fin n × Fin n) (l : L_idx) :
    l ∈ band1CloseSet spec st v ↔ st.lineState l = 1 ∧ v ∈ spec.linePts l := by
  unfold band1CloseSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ l, h⟩⟩

private lemma mem_band2KillerSet_iff {n : ℕ} {C L_idx : Type*}
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v w : Fin n × Fin n) :
    w ∈ band2KillerSet spec st v ↔ w ∈ st.openSet ∧ ∃ p ∈ st.placed, spec.isBand2Triple p w v := by
  unfold band2KillerSet
  rw [Finset.mem_filter]

private lemma mem_band3KillerSet_iff {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (st : FullProcessState n L_idx) (v w : Fin n × Fin n) :
    w ∈ band3KillerSet spec st v ↔
      w ∈ st.openSet ∧ v ∈ geometricBlocked st.placed w ∧
      w ∉ band2KillerSet spec st v ∧ ∀ l ∈ band1CloseSet spec st v, w ∉ spec.linePts l := by
  unfold band3KillerSet
  rw [Finset.mem_filter]

/-- Polymorphic 3-band geometric deletion decomposition (avoids unfolding `concretePaperSpecFull`). -/
theorem card_open_geomBlocked_le_threeBand_gen {n R0 RB2 : ℕ} {C : Type*}
    (spec : ThreeBandSpec n C (PaperBand1LineIdx n R0))
    (hLine : ∀ l : PaperBand1LineIdx n R0, spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept)
    (hB2Eq : spec.isBand2Triple = isLatticeBand2Triple R0 RB2)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) {w : Fin n × Fin n} :
    ((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card ≤
      1 +
      Fintype.card (PaperBand1DirIdx R0) * maxOpenBand1LineInterCard st A +
      (∑ r ∈ Finset.Ioc R0 RB2, ∑ d ∈ canonPrimDirsOfHeight r,
        (lineThroughPt d w ∩ (st.openSet ∩ A)).card) +
      (band3KillerSet spec st w ∩ (st.openSet ∩ A)).card := by
  let E_w : Finset (Fin n × Fin n) := {w}
  let E_b1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
      latticeLinePts (band1LineOfPtDir d w).dir (band1LineOfPtDir d w).toLatticeIntercept ∩ (st.openSet ∩ A)
  let E_b2 : Finset (Fin n × Fin n) :=
    (Finset.Ioc R0 RB2).biUnion fun r =>
      (canonPrimDirsOfHeight r).biUnion fun d =>
        lineThroughPt d w ∩ (st.openSet ∩ A)
  let E_b3 : Finset (Fin n × Fin n) := band3KillerSet spec st w ∩ (st.openSet ∩ A)
  have hSub : (st.openSet ∩ A) ∩ geometricBlocked st.placed w ⊆ E_w ∪ E_b1 ∪ E_b2 ∪ E_b3 := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨huOA, huG⟩
    by_cases huw : u = w
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_singleton.mpr huw)))
    · rcases Finset.mem_filter.mp huG with ⟨_, hEqW | ⟨p, hpPl, hCol⟩⟩
      · exact (huw hEqW).elim
      · -- Classify by `r = rInfVec (primVec (u - w))`!
        let vec : ℤ × ℤ := ((u.1 : ℤ) - (w.1 : ℤ), (u.2 : ℤ) - (w.2 : ℤ))
        have hVecNe : vec ≠ (0, 0) := by
          intro h0; apply huw
          have h1 : (u.1 : ℤ) = (w.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only [vec] at this; omega
          have h2 : (u.2 : ℤ) = (w.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only [vec] at this; omega
          exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
        let e := primVec vec
        have hePrim : IsPrimitiveVec e := isPrimitiveVec_primVec hVecNe
        have hePos : 1 ≤ rInfVec e := by
          by_contra h0; push Not at h0
          have hr0 : rInfVec e = 0 := by omega
          unfold rInfVec at hr0
          have h1 : e.1 = 0 := Int.natAbs_eq_zero.mp (by omega)
          have h2 : e.2 = 0 := Int.natAbs_eq_zero.mp (by omega)
          have hMul := mul_primVec_eq vec
          have he0 : e = (0, 0) := Prod.ext h1 h2
          rw [show primVec vec = (0, 0) from he0] at hMul; simp at hMul; exact hVecNe hMul.symm
        by_cases hB1 : rInfVec e ≤ R0
        · apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
          rcases exists_paperBand1Dir_parallel_of_rInf_le hePrim hB1 with ⟨d, hDet⟩
          refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, Finset.mem_inter.mpr ⟨?_, huOA⟩⟩
          have hwL := mem_latticeLinePts_band1LineOfPtDir d w
          have hEqW := (Finset.mem_filter.mp hwL).2
          have hDirEq : (band1LineOfPtDir d w).dir = d.1 := rfl
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
          rw [hDirEq] at hEqW ⊢
          have hDetV : det2 d.1 vec = 0 := by
            have hM := mul_primVec_eq vec
            rw [← hM, det2_smul_right, hDet, mul_zero]
          unfold det2 at hDetV; dsimp only [vec] at hDetV; linarith only [hEqW, hDetV]
        · push Not at hB1
          by_cases hB2 : rInfVec e ≤ RB2
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            let d_c : ℤ × ℤ := if (0 < e.1 ∨ (e.1 = 0 ∧ 0 < e.2)) then e else (-e.1, -e.2)
            have he1Bd : |e.1| ≤ (rInfVec e : ℤ) := by
              unfold rInfVec; rw [← Int.natCast_natAbs]; exact_mod_cast le_max_left e.1.natAbs e.2.natAbs
            have he2Bd : |e.2| ≤ (rInfVec e : ℤ) := by
              unfold rInfVec; rw [← Int.natCast_natAbs]; exact_mod_cast le_max_right e.1.natAbs e.2.natAbs
            have hdcMem : d_c ∈ canonPrimDirsOfHeight (rInfVec e) := by
              unfold canonPrimDirsOfHeight
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_, ?_, ?_⟩
              · dsimp only [d_c]; split_ifs
                · exact abs_le.mp he1Bd
                · exact abs_le.mp (by rw [abs_neg]; exact he1Bd)
              · dsimp only [d_c]; split_ifs
                · exact abs_le.mp he2Bd
                · exact abs_le.mp (by rw [abs_neg]; exact he2Bd)
              · dsimp only [d_c]; split_ifs
                · rfl
                · unfold rInfVec; simp
              · dsimp only [d_c]; split_ifs with hPos
                · exact hPos
                · push Not at hPos
                  by_cases h1 : e.1 < 0
                  · exact Or.inl (by omega)
                  · have h10 : e.1 = 0 := by omega
                    have h20 : e.2 ≠ 0 := fun h2 => by
                      have : rInfVec e = 0 := by unfold rInfVec; simp [h10, h2]
                      omega
                    have h2lt : e.2 < 0 := by have := hPos.2 h10; omega
                    exact Or.inr ⟨by omega, by omega⟩
              · dsimp only [d_c]; split_ifs
                · exact hePrim
                · unfold IsPrimitiveVec at hePrim ⊢; simp [hePrim]
            refine Finset.mem_biUnion.mpr ⟨rInfVec e, Finset.mem_Ioc.mpr ⟨hB1, hB2⟩,
              Finset.mem_biUnion.mpr ⟨d_c, hdcMem, Finset.mem_inter.mpr ⟨?_, huOA⟩⟩⟩
            unfold lineThroughPt latticeLinePts
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
            have hDetE : det2 e vec = 0 := by
              have hM := mul_primVec_eq vec
              rw [← hM, det2_smul_right]; unfold det2; ring
            have hDetDc : det2 d_c vec = 0 := by
              dsimp only [d_c]; split_ifs
              · exact hDetE
              · unfold det2 at hDetE ⊢; dsimp only at hDetE ⊢; linarith only [hDetE]
            unfold det2 at hDetDc; dsimp only [vec] at hDetDc; linarith only [hDetDc]
          · push Not at hB2
            apply Finset.mem_union_right
            refine Finset.mem_inter.mpr ⟨?_, huOA⟩
            rw [mem_band3KillerSet_iff]
            refine ⟨(Finset.mem_inter.mp huOA).1, ?_, ?_, ?_⟩
            · unfold geometricBlocked; rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ w, Or.inr ⟨p, hpPl, by
                unfold Collinear Process.toZ at hCol ⊢; dsimp only at hCol ⊢; linarith only [hCol]⟩⟩
            · intro huB2
              rcases ((mem_band2KillerSet_iff spec st w u).mp huB2).2 with ⟨q, _, hTrip⟩
              rw [hB2Eq] at hTrip
              rcases hTrip with ⟨hqu, _, _, hColQ, _, hRB2Le⟩
              have hDiffUQ : ((u.1 : ℤ) - (q.1 : ℤ), (u.2 : ℤ) - (q.2 : ℤ)) ≠ (0, 0) := by
                intro h0; apply hqu.symm
                have h1 : (u.1 : ℤ) = (q.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
                have h2 : (u.2 : ℤ) = (q.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
                exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
              have hDetQU : det2 ((u.1 : ℤ) - (q.1 : ℤ), (u.2 : ℤ) - (q.2 : ℤ)) vec = 0 := by
                unfold det2; dsimp only [vec]
                unfold Collinear Process.toZ at hColQ; dsimp only at hColQ; linarith only [hColQ]
              have hRInfEq : rInfVec (primVec ((u.1 : ℤ) - (q.1 : ℤ), (u.2 : ℤ) - (q.2 : ℤ))) = rInfVec e :=
                primVec_rInf_eq_of_det2_zero hDiffUQ hVecNe hDetQU
              omega
            · intro l hl huL
              have hwL : w ∈ spec.linePts l := ((mem_band1CloseSet_iff spec st w l).mp hl).2
              rw [hLine l] at hwL huL
              have hEqW : l.dir.1 * (w.2 : ℤ) - l.dir.2 * (w.1 : ℤ) = l.toLatticeIntercept :=
                (Finset.mem_filter.mp hwL).2
              have hEqU : l.dir.1 * (u.2 : ℤ) - l.dir.2 * (u.1 : ℤ) = l.toLatticeIntercept :=
                (Finset.mem_filter.mp huL).2
              have hDetLV : det2 l.dir vec = 0 := by
                unfold det2; dsimp only [vec]; linarith only [hEqW, hEqU]
              have hDetLE : det2 l.dir e = 0 := by
                have hM := mul_primVec_eq vec
                have hgPos : ((gcdVec vec : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hVecNe).ne'
                have hScale : ((gcdVec vec : ℕ) : ℤ) * det2 l.dir e = 0 := by
                  rw [← det2_smul_right, hM]; exact hDetLV
                exact (mul_eq_zero.mp hScale).resolve_left hgPos
              have hRInfEq := rInfVec_eq_of_isPrimitiveVec_det2_zero (paperBand1Dir_isPrimitiveVec l.dirIdx) hePrim hDetLE
              have hR0Le := paperBand1Dir_rInfVec_le l.dirIdx
              omega
  have hU := le_trans (Finset.card_le_card hSub)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hEw : E_w.card = 1 := Finset.card_singleton w
  have hEb1 : E_b1.card ≤ Fintype.card (PaperBand1DirIdx R0) * maxOpenBand1LineInterCard st A := by
    calc E_b1.card ≤ ∑ d : PaperBand1DirIdx R0,
          (latticeLinePts (band1LineOfPtDir d w).dir (band1LineOfPtDir d w).toLatticeIntercept ∩ (st.openSet ∩ A)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d : PaperBand1DirIdx R0, maxOpenBand1LineInterCard st A :=
          Finset.sum_le_sum fun d _ => card_line_inter_openSet_le_maxOpen st A _
      _ = Fintype.card (PaperBand1DirIdx R0) * maxOpenBand1LineInterCard st A := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hEb2 : E_b2.card ≤ ∑ r ∈ Finset.Ioc R0 RB2, ∑ d ∈ canonPrimDirsOfHeight r,
      (lineThroughPt d w ∩ (st.openSet ∩ A)).card :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  have hEb3 : E_b3.card = (band3KillerSet spec st w ∩ (st.openSet ∩ A)).card := rfl
  omega

/-- **DETERMINISTIC 3-BAND GEOMETRIC DELETION DECOMPOSITION ON ANY SUBSET `A`** (`card_open_geomBlocked_le_threeBand`). -/
theorem card_open_geomBlocked_le_threeBand {n : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) {w : Fin n × Fin n} (_hwNotPl : w ∉ st.placed) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    ((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card ≤
      1 +
      Fintype.card (PaperBand1DirIdx R0) * maxOpenBand1LineInterCard st A +
      (∑ r ∈ Finset.Ioc R0 RB2, ∑ d ∈ canonPrimDirsOfHeight r,
        (lineThroughPt d w ∩ (st.openSet ∩ A)).card) +
      (band3KillerSet spec st w ∩ (st.openSet ∩ A)).card :=
  card_open_geomBlocked_le_threeBand_gen (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1)
    (fun _ => rfl) rfl st A

/-! ### 3. Band-1 Corner-Grazing Line-Cell Packing Tail (`concretePaperSpecFull_band1LineCornerGrazing_tail`) -/

/-- A Band-1 line-cell `(l, c)` is substantial iff `|linePts l ∩ cellPts c| ≥ n^{1 - 0.10 * certEps0}`. -/
def isBand1SubstCell {n : ℕ} (hn : 0 < n) (R0 M_dir : ℕ)
    (l : PaperBand1LineIdx n R0) (c : PaperRefinedCell R0) : Prop :=
  (n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0) ≤
    ((latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ)

/-- **ZERO NON-SELF COLLINEAR BAND-3 OVERLAP ON ANY BAND-1 LINE**:
    Under `FullBand1Invariant` and `StateInvariant`, every `z ≠ u` in `band3KillerSet spec st u`
    has `rInfVec (primVec (z - u)) > RB2 ≥ R0`, whereas every Band-1 line `l` has
    `rInfVec l.dir ≤ R0`, so `band3KillerSet spec st u ∩ spec.linePts l ⊆ {u}`! -/
lemma band3KillerSet_inter_band1Line_subset_singleton {n k : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (hR0RB2 : R0 ≤ RB2) (C0 uMax eta1 : ℝ)
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (hInv1 : FullBand1Invariant (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st)
    (hInvSt : StateInvariant k st.toProcessState)
    (l : PaperBand1LineIdx n R0) {u : Fin n × Fin n}
    (huOpen : u ∈ st.openSet)
    (huL : u ∈ latticeLinePts l.dir l.toLatticeIntercept) :
    band3KillerSet (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) st u ∩
      latticeLinePts l.dir l.toLatticeIntercept ⊆ {u} := by
  intro z hz
  rw [Finset.mem_singleton]
  by_contra huz
  rcases Finset.mem_inter.mp hz with ⟨hzB3, hzL⟩
  rcases band3KillerSet_rInf_gt_RB2 hn R0 M_dir RB2 C0 uMax eta1 st hInv1 hInvSt huOpen hzB3 huz with ⟨p, _, _, _, _, hGt⟩
  have hDiffNe : ((z.1 : ℤ) - (u.1 : ℤ), (z.2 : ℤ) - (u.2 : ℤ)) ≠ (0, 0) := by
    intro h0; apply huz
    have h1 : (z.1 : ℤ) = (u.1 : ℤ) := by have := congrArg Prod.fst h0; dsimp only at this; omega
    have h2 : (z.2 : ℤ) = (u.2 : ℤ) := by have := congrArg Prod.snd h0; dsimp only at this; omega
    exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (Fin.ext (by exact_mod_cast h2))
  have huEq := (Finset.mem_filter.mp huL).2
  have hzEq := (Finset.mem_filter.mp hzL).2
  have hDet : det2 l.dir ((z.1 : ℤ) - (u.1 : ℤ), (z.2 : ℤ) - (u.2 : ℤ)) = 0 := by
    unfold det2; dsimp only; linarith only [huEq, hzEq]
  have hdPrim : IsPrimitiveVec l.dir := paperBand1Dir_isPrimitiveVec l.dirIdx
  have hdR0 : rInfVec l.dir ≤ R0 := paperBand1Dir_rInfVec_le l.dirIdx
  have hDetPrim : det2 l.dir (primVec ((z.1 : ℤ) - (u.1 : ℤ), (z.2 : ℤ) - (u.2 : ℤ))) = 0 := by
    have hM := mul_primVec_eq ((z.1 : ℤ) - (u.1 : ℤ), (z.2 : ℤ) - (u.2 : ℤ))
    have hgPos : ((gcdVec ((z.1 : ℤ) - (u.1 : ℤ), (z.2 : ℤ) - (u.2 : ℤ)) : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (gcdVec_pos_of_ne_zero hDiffNe).ne'
    have hScale : ((gcdVec ((z.1 : ℤ) - (u.1 : ℤ), (z.2 : ℤ) - (u.2 : ℤ)) : ℕ) : ℤ) *
        det2 l.dir (primVec ((z.1 : ℤ) - (u.1 : ℤ), (z.2 : ℤ) - (u.2 : ℤ))) = 0 := by
      rw [← det2_smul_right, hM]; exact hDet
    exact (mul_eq_zero.mp hScale).resolve_left hgPos
  have hEqR := rInfVec_eq_of_isPrimitiveVec_det2_zero hdPrim (isPrimitiveVec_primVec hDiffNe) hDetPrim
  omega

/-- **CORNER-GRAZING BAND-1 LINE-CELL FIRST-FAILURE PACKING TAIL**:
    Across ALL steps `k < N`, ALL Band-1 lines `l`, and ALL active corner-grazing cells
    `c ∈ A_cur k` (`¬ isBand1SubstCell hn R0 M_dir l c`), the probability that
    `|(ω k).openSet ∩ cellPts c ∩ linePts l| > ((5 / 10000) * certEpsDir / n) * concreteQRef k c`
    before `prefixStop rStop` is `≤ (N * |PaperBand1LineIdx| * |paperRefinedCellFinset| * e) * (1 / 4)^s`! -/
theorem concretePaperSpecFull_band1LineCornerGrazing_tail
    {n : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (hR0RB2 : R0 ≤ RB2)
    (C0 uMax eta1 : ℝ) (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hBand2Sharp : 20 * C0 * uMax * eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {c_cell c_qRef Q_min p_col_max M_4cyc E_b3 : ℝ}
    (hcCell : 0 < c_cell) (hcRef : 0 < c_qRef) (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (hM40 : 0 ≤ M_4cyc) (hExpEB3 : Real.exp E_b3 ≤ 3)
    (hPairCap1 : (Nat.floor (certMass * (n : ℝ)) : ℝ) *
      (((extMomentOrder n : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1)
    -- Deterministic corner-grazing threshold absorption into `((5 / 10000) * certEpsDir / n) * concreteQRef`:
    (hCalB1Graz :
      16 * (extMomentOrder n : ℝ) ≤
        ((25 / 100000 : ℝ) * certEpsDir * c_qRef) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) ∧
      48 * ((n : ℝ) ^ (-(9999 / 100000 : ℝ) * certEps0)) ≤ (25 / 100000 : ℝ) * certEpsDir * c_cell)
    (hQCellAll : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c ≤
          concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c ∧
        c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c)
    (hGoodStep : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        st.aborted = false ∧
        (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
        (∀ v, spec.hLowMax j + spec.pSub j v ≤ 1) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (h_lo : ℕ → (Fin n × Fin n) → ℝ)
    (hh0 : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ v, 0 ≤ h_lo j v)
    (hhMax : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ v,
      h_lo j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
    (hHazB3 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
      (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      j < prefixStop rStop ω →
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ v ∈ st.openSet, h_lo j v ≤ band3DelProb spec j st v + pSubLive spec j v)
    (hCancel : ∀ (j : ℕ) (_hj : j < Nat.floor (certMass * (n : ℝ)))
      (c : PaperRefinedCell R0),
      c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j →
      ∀ v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
        Real.exp (-(∑ i ∈ Finset.range j, h_lo i v)) ≤
          Real.exp E_b3 *
            Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let s := extMomentOrder n
    μ.probOf (fun ω => ∃ k : Fin N, k.1 ≤ prefixStop rStop ω ∧
        ∃ l : PaperBand1LineIdx n R0, ∃ c ∈ spec.A_cur k.1,
          ¬ isBand1SubstCell hn R0 M_dir l c ∧
          ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c <
            (((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)) ≤
      ((N : ℝ) * (Fintype.card (PaperBand1LineIdx n R0) : ℝ) *
        ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) := by
  intro hn N spec μ s
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hEpsDirPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
  have hSingle : ∀ (k : Fin N) (l : PaperBand1LineIdx n R0) (c : PaperRefinedCell R0),
      c ∈ spec.A_cur k.1 → ¬ isBand1SubstCell hn R0 M_dir l c →
      μ.probOf (fun ω => k.1 ≤ prefixStop rStop ω ∧
        ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c <
          (((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)) ≤
      Real.exp 1 * ((1 / 4 : ℝ) ^ s) := by
    intro k l c hc hNotSub
    let L : Finset (Fin n × Fin n) := latticeLinePts l.dir l.toLatticeIntercept
    let A := L ∩ paperRefinedCellPts hn R0 M_dir c
    let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c
    have hqSlPos : 0 < qSl := Real.exp_pos _
    have hALt : (A.card : ℝ) < (n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0) := not_le.mp hNotSub
    let M_thr : ℝ := 16 * (s : ℝ) + 48 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl
    have hThrLe : M_thr ≤ ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) *
        concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
      have hQ := hQCellAll k.1 k.2 c hc
      have h1 : 16 * (s : ℝ) ≤ ((25 / 100000 : ℝ) * certEpsDir / (n : ℝ)) *
          concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
        have hPowSplit : (n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0) / (n : ℝ) =
            (n : ℝ) ^ ((96 / 100 : ℝ) * certEps0) := by
          rw [Real.rpow_add hnPos, Real.rpow_one]; field_simp [hnPos.ne']
        calc 16 * (s : ℝ) ≤ ((25 / 100000 : ℝ) * certEpsDir * c_qRef) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) :=
              hCalB1Graz.1
          _ = ((25 / 100000 : ℝ) * certEpsDir / (n : ℝ)) * (c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0))) := by
              rw [← hPowSplit]; ring
          _ ≤ ((25 / 100000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c :=
              mul_le_mul_of_nonneg_left hQ.2 (by positivity)
      have h2 : 48 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl ≤
          ((25 / 100000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
        have hPowEq : (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) =
            (n : ℝ) * ((n : ℝ) ^ (-(9999 / 100000 : ℝ) * certEps0)) := by
          rw [show (1 : ℝ) - (9999 / 100000 : ℝ) * certEps0 = 1 + (-(9999 / 100000 : ℝ) * certEps0) by ring,
              Real.rpow_add hnPos, Real.rpow_one]
        calc 48 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl
            = (48 * ((n : ℝ) ^ (-(9999 / 100000 : ℝ) * certEps0))) * ((n : ℝ) * qSl) := by rw [hPowEq]; ring
          _ ≤ ((25 / 100000 : ℝ) * certEpsDir * c_cell) * ((n : ℝ) * qSl) :=
              mul_le_mul_of_nonneg_right hCalB1Graz.2 (by positivity)
          _ = ((25 / 100000 : ℝ) * certEpsDir / (n : ℝ)) * (c_cell * ((n : ℝ) ^ 2) * qSl) := by
              field_simp [hnPos.ne']
          _ ≤ ((25 / 100000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c :=
              mul_le_mul_of_nonneg_left hQ.1 (by positivity)
      dsimp only [M_thr]
      have hEq5 : ((25 / 100000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c +
          ((25 / 100000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c =
          ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by ring
      linarith only [h1, h2, hEq5]
    let W_tot : ℝ := 3 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl
    have hWNN : 0 ≤ W_tot := by dsimp only [W_tot]; positivity
    have hSltM : (s : ℝ) < M_thr := by
      dsimp only [M_thr]
      have hsNN : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      have h2Pos : 0 < 48 * ((n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0)) * qSl := by positivity
      linarith only [hsNN, h2Pos]
    have hRat : W_tot / (M_thr - (s : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (sub_pos.mpr hSltM)]
      dsimp only [W_tot, M_thr]
      have hsNN : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      have hPowNN : 0 ≤ (n : ℝ) ^ (1 - (9999 / 100000 : ℝ) * certEps0) * qSl := by positivity
      linarith only [hsNN, hPowNN]
    have hPack := concretePaperSpecFull_mixed_packing_tail_sharp hn R0 M_dir RB2 C0 uMax eta1 rStop
      (F := {u // u ∈ A}) (fun _ => ∅) (fun u => {u.1}) (fun _ => Finset.disjoint_empty_left _)
      0 1 (fun _ => by simp) (fun _ => by simp)
      (fun ω => Finset.univ.filter (fun u : {u // u ∈ A} => u.1 ∈ (ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet))
      k.2.le
      (fun ω f hf => ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hf).2⟩)
      (fun ω x _ y _ hxy => by
        simp only [Finset.empty_union, Finset.disjoint_singleton]
        exact fun h => hxy (Subtype.ext h))
      (s := s) (fun _ _ => 1) h_lo (h_site_max := certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
      (Q_min := Q_min) (p_col_max := p_col_max) (M_4cyc := M_4cyc) (W_tot := W_tot) (M := M_thr)
      hSltM hQPos hColNN hM40 (by unfold certAlphaDiscDerivMax; have := Real.log_nonneg hn1; positivity)
      (fun _ _ _ => zero_le_one) (fun j hj v => hh0 j (lt_trans hj k.2) v)
      (fun j hj v => hhMax j (lt_trans hj k.2) v)
      (fun j hj ω hI => by
        rcases hGoodStep j (lt_trans hj k.2) ω hI with ⟨hNA, hQGe, hSubAll, hColAll, hM4All⟩
        refine ⟨hNA, hQGe, fun v => ?_, fun z => ?_,
          fun v hv => hHazB3 j (lt_trans hj k.2) ω hI v hv,
          fun u hu v hv huv hHS => hColAll u hu v hv huv hHS,
          fun u hu v hv huv => ?_⟩
        · have hLow0 : 0 ≤ spec.hLowMax j := by
            change 0 ≤ concreteHLowMax C0 uMax eta1 n j; unfold concreteHLowMax
            have := Real.log_nonneg hn1; positivity
          linarith only [hSubAll v, hLow0]
        · calc (∑ c' ∈ spec.A_cur j,
                if z ∈ (ω ⟨j, Nat.lt_succ_of_le (lt_trans hj k.2).le⟩).openSet ∩ spec.cellPts c' then
                  spec.pCell j c' / (((ω ⟨j, Nat.lt_succ_of_le (lt_trans hj k.2).le⟩).openSet ∩ spec.cellPts c').card : ℝ)
                else 0)
              ≤ ∑ c' ∈ spec.A_cur j, spec.pCell j c' := by
                refine Finset.sum_le_sum fun c' hc' => ?_
                split_ifs with hz
                · have hCardGe1 : (1 : ℝ) ≤ (((ω ⟨j, Nat.lt_succ_of_le (lt_trans hj k.2).le⟩).openSet ∩ spec.cellPts c').card : ℝ) := by
                    exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
                  exact div_le_self (spec.hp0 j c' hc') hCardGe1
                · exact spec.hp0 j c' hc'
            _ = 1 := spec.hpSum j
        · exact hM4All u hu v hv huv)
      (by
        have hExpBand2 : Real.exp (20 * C0 * uMax * eta1 * ((k.1 : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
            (n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0) := by
          rw [Real.rpow_def_of_pos hnPos]
          apply Real.exp_le_exp.mpr
          have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
          have hkMass : (k.1 : ℝ) / (n : ℝ) ≤ certMass :=
            (div_le_iff₀ hnPos).mpr (le_trans (Nat.cast_le.mpr k.2.le) (Nat.floor_le (by unfold certMass; positivity)))
          have h1 : 20 * C0 * uMax * eta1 * ((k.1 : ℝ) / (n : ℝ)) ≤ (1 / 100000 : ℝ) * certEps0 :=
            le_trans (mul_le_mul_of_nonneg_left hkMass (by positivity)) hBand2Sharp
          nlinarith only [h1, hLogNN]
        have hEach : ∀ u : {u // u ∈ A},
            (1 : ℝ) * Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j u.1)) ≤
              3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl := fun u => by
          rw [one_mul]
          have hC := hCancel k.1 k.2 c hc u.1 (Finset.mem_inter.mp u.2).2
          exact le_trans hC (mul_le_mul_of_nonneg_right
            (mul_le_mul hExpEB3 hExpBand2 (Real.exp_pos _).le (by norm_num)) hqSlPos.le)
        calc (∑ f : {u // u ∈ A},
                (∏ u ∈ ({f.1} : Finset (Fin n × Fin n)), Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j u))) *
                ∏ z ∈ (∅ : Finset (Fin n × Fin n)), (∑ j ∈ Finset.range k.1, (1 : ℝ) * Real.exp (-(∑ i ∈ Finset.range j, h_lo i z))))
            = ∑ f : {u // u ∈ A}, (1 : ℝ) * Real.exp (-(∑ j ∈ Finset.range k.1, h_lo j f.1)) := by
                simp
          _ ≤ ∑ _f : {u // u ∈ A}, (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl) :=
                Finset.sum_le_sum fun f _ => hEach f
          _ = (A.card : ℝ) * (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ ≤ ((n : ℝ) ^ (1 - (1 / 10 : ℝ) * certEps0)) * (3 * ((n : ℝ) ^ ((1 / 100000 : ℝ) * certEps0)) * qSl) :=
                mul_le_mul_of_nonneg_right hALt.le (by positivity)
          _ = W_tot := by
                dsimp only [W_tot]
                rw [show (1 : ℝ) - (9999 / 100000 : ℝ) * certEps0 =
                      (1 - (1 / 10 : ℝ) * certEps0) + (1 / 100000 : ℝ) * certEps0 by ring,
                    Real.rpow_add hnPos]; ring)
    have hExpLe : Real.exp (((s * 0 : ℕ) : ℝ) * (((s * 1 : ℕ) : ℝ) * (certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))) +
        (k.1 : ℝ) * ((((s * 1 : ℕ) : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min))) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      simp only [mul_zero, Nat.cast_zero, zero_mul, zero_add, mul_one]
      have hkN : (k.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr k.2.le
      exact le_trans (mul_le_mul_of_nonneg_right hkN (by positivity)) hPairCap1
    have hPowLe : (W_tot / (M_thr - (s : ℝ))) ^ s ≤ (1 / 4 : ℝ) ^ s :=
      pow_le_pow_left₀ (div_nonneg hWNN (sub_pos.mpr hSltM).le) hRat s
    have hEvMono : μ.probOf (fun ω => k.1 ≤ prefixStop rStop ω ∧
          ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c <
            (((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)) ≤
        μ.probOf (fun ω => k.1 ≤ prefixStop rStop ω ∧
          M_thr ≤ ((Finset.univ.filter (fun u : {u // u ∈ A} => u.1 ∈ (ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet)).card : ℝ)) := by
      refine μ.probOf_mono ?_
      rintro ω ⟨hLe, hGt⟩
      refine ⟨hLe, ?_⟩
      have hCardEq : (Finset.univ.filter (fun u : {u // u ∈ A} =>
            u.1 ∈ (ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet)).card =
          ((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu
          have hO := (Finset.mem_filter.mp hu).2
          rcases Finset.mem_inter.mp u.2 with ⟨huL, huC⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hO, huC⟩, huL⟩
        · intro u₁ _ u₂ _ h; exact Subtype.ext h
        · intro u hu
          rcases Finset.mem_inter.mp hu with ⟨hOC, huL⟩
          rcases Finset.mem_inter.mp hOC with ⟨huO, huC⟩
          exact ⟨⟨u, Finset.mem_inter.mpr ⟨huL, huC⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huO⟩, rfl⟩
      rw [hCardEq]; linarith only [hThrLe, hGt]
    exact le_trans (le_trans hEvMono hPack) (mul_le_mul hExpLe hPowLe
      (pow_nonneg (div_nonneg hWNN (sub_pos.mpr hSltM).le) s) (Real.exp_pos _).le)
  -- Union bound over `Fin N × PaperBand1LineIdx n R0 × {c // c ∈ paperRefinedCellFinset R0 M_dir}`!
  let Idx := Fin N × PaperBand1LineIdx n R0 × {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}
  let Ev : Idx → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop := fun p ω =>
    p.2.2.1 ∈ spec.A_cur p.1.1 ∧ ¬ isBand1SubstCell hn R0 M_dir p.2.1 p.2.2.1 ∧
    p.1.1 ≤ prefixStop rStop ω ∧
    ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 p.1.1 p.2.2.1 <
      (((ω ⟨p.1.1, Nat.lt_succ_of_le p.1.2.le⟩).openSet ∩ spec.cellPts p.2.2.1 ∩ spec.linePts p.2.1).card : ℝ)
  have hSubU : μ.probOf (fun ω => ∃ k : Fin N, k.1 ≤ prefixStop rStop ω ∧
        ∃ l : PaperBand1LineIdx n R0, ∃ c ∈ spec.A_cur k.1,
          ¬ isBand1SubstCell hn R0 M_dir l c ∧
          ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c <
            (((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)) ≤
      μ.probOf (fun ω => ∃ p : Idx, Ev p ω) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨k, hkI, l, c, hc, hNS, hGt⟩
    have hcMem : c ∈ paperRefinedCellFinset R0 M_dir := (paperRefinedCell_active_properties k.2 hc).1
    exact ⟨(k, l, ⟨c, hcMem⟩), hc, hNS, hkI, hGt⟩
  have hPerP : ∀ p : Idx, μ.probOf (Ev p) ≤ Real.exp 1 * ((1 / 4 : ℝ) ^ s) := fun ⟨k, l, ⟨c, hcM⟩⟩ => by
    by_cases hC : c ∈ spec.A_cur k.1 ∧ ¬ isBand1SubstCell hn R0 M_dir l c
    · exact le_trans (μ.probOf_mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩) (hSingle k l c hC.1 hC.2)
    · have h0 : μ.probOf (Ev (k, l, ⟨c, hcM⟩)) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hC
        · rfl
      rw [h0]; positivity
  calc _ ≤ μ.probOf (fun ω => ∃ p : Idx, Ev p ω) := hSubU
    _ ≤ ∑ p : Idx, μ.probOf (Ev p) := μ.probOf_exists_univ_le _
    _ ≤ ∑ _p : Idx, (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := Finset.sum_le_sum fun p _ => hPerP p
    _ = (Fintype.card Idx : ℝ) * (Real.exp 1 * ((1 / 4 : ℝ) ^ s)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
        dsimp only [Idx]
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]; ring

/-! ### 4. Substantial Band-1 Line-Cell `(D - 1)`-Direction Frozen Metzler-Doob Tracking -/

/-- The `D - 1` Band-1 directions other than `d₀`. -/
abbrev OtherDir {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) := { d : PaperBand1DirIdx R0 // d ≠ d₀ }

/-- `(D - 1)`-bit Band-1 signature omitting direction `d₀`. -/
abbrev OtherSig {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) := OtherDir d₀ → Bool

/-- Extend a `(D - 1)`-bit signature `σ'` by setting coordinate `d₀` to `b : Bool`. -/
def extSig {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) (b : Bool) (σ' : OtherSig d₀) : Band1StateSig R0 :=
  fun d => if h : d = d₀ then b else σ' ⟨d, h⟩

/-- Restrict a `D`-bit signature `σ` to `OtherDir d₀`. -/
def restrictSig {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) (σ : Band1StateSig R0) : OtherSig d₀ :=
  fun d' => σ d'.1

lemma extSig_d0 {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) (b : Bool) (σ' : OtherSig d₀) :
    extSig d₀ b σ' d₀ = b := by unfold extSig; simp

lemma extSig_other {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) (b : Bool) (σ' : OtherSig d₀) (d' : OtherDir d₀) :
    extSig d₀ b σ' d'.1 = σ' d' := by simp only [extSig, d'.2, ↓reduceDIte]

/-- Subset of `st.openSet ∩ A` whose `(D - 1)` non-`d₀` Band-1 signature equals `σ'`. -/
noncomputable def otherStateLabeledOpenSet {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) (d₀ : PaperBand1DirIdx R0) (σ' : OtherSig d₀) :
    Finset (Fin n × Fin n) :=
  (st.openSet ∩ A).filter fun u => restrictSig d₀ (siteStateSig st u) = σ'

lemma sum_otherStateLabeledOpenSet_card {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (A : Finset (Fin n × Fin n)) (d₀ : PaperBand1DirIdx R0) :
    (∑ σ' : OtherSig d₀, ((otherStateLabeledOpenSet st A d₀ σ').card : ℝ)) =
      ((st.openSet ∩ A).card : ℝ) := by
  have hNat : (∑ σ' : OtherSig d₀, (otherStateLabeledOpenSet st A d₀ σ').card) = (st.openSet ∩ A).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, otherStateLabeledOpenSet, Finset.mem_filter]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨restrictSig d₀ (siteStateSig st u), h, rfl⟩⟩
    · intro σ₁ _ σ₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  exact_mod_cast hNat

/-- On any subset `A ⊆ latticeLinePts l.dir l.toLatticeIntercept`, EVERY site `u ∈ A` shares the
    exact same `d₀ = l.dirIdx` line `l`, so `siteStateSig st u l.dirIdx = decide (st.lineState l = 1)`! -/
lemma siteStateSig_on_band1Line_eq {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (l : PaperBand1LineIdx n R0) {u : Fin n × Fin n}
    (huL : u ∈ latticeLinePts l.dir l.toLatticeIntercept) :
    siteStateSig st u l.dirIdx = decide (st.lineState l = 1) := by
  unfold siteStateSig
  have hlEq : l = band1LineOfPtDir l.dirIdx u := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l u).mp huL
  rw [← hlEq]

/-- Exact bijection between `otherStateLabeledOpenSet st A l.dirIdx σ'` and
    `stateLabeledOpenSet st A (extSig l.dirIdx (decide (st.lineState l = 1)) σ')` for `A ⊆ linePts l`! -/
lemma otherStateLabeledOpenSet_eq_stateLabeled {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (l : PaperBand1LineIdx n R0) (A : Finset (Fin n × Fin n))
    (hAL : A ⊆ latticeLinePts l.dir l.toLatticeIntercept) (σ' : OtherSig l.dirIdx) :
    otherStateLabeledOpenSet st A l.dirIdx σ' =
      stateLabeledOpenSet st A (extSig l.dirIdx (decide (st.lineState l = 1)) σ') := by
  ext u
  simp only [otherStateLabeledOpenSet, stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter]
  refine ⟨fun ⟨⟨hO, hA⟩, hR⟩ => ⟨⟨hO, hA⟩, ?_⟩, fun ⟨⟨hO, hA⟩, hS⟩ => ⟨⟨hO, hA⟩, ?_⟩⟩
  · funext d
    by_cases hd : d = l.dirIdx
    · subst hd; rw [extSig_d0]; exact siteStateSig_on_band1Line_eq st l (hAL hA)
    · rw [show extSig l.dirIdx (decide (st.lineState l = 1)) σ' d = σ' ⟨d, hd⟩ from extSig_other l.dirIdx _ σ' ⟨d, hd⟩]
      exact congrFun hR ⟨d, hd⟩
  · funext d'
    have hD := congrFun hS d'.1
    rw [extSig_other] at hD; exact hD

/-- When `b ≠ decide (st.lineState l = 1)`, `stateLabeledOpenSet st A (extSig l.dirIdx b σ') = ∅` for `A ⊆ linePts l`! -/
lemma stateLabeledOpenSet_extSig_empty_of_ne {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (l : PaperBand1LineIdx n R0) (A : Finset (Fin n × Fin n))
    (hAL : A ⊆ latticeLinePts l.dir l.toLatticeIntercept)
    {b : Bool} (hb : b ≠ decide (st.lineState l = 1)) (σ' : OtherSig l.dirIdx) :
    stateLabeledOpenSet st A (extSig l.dirIdx b σ') = ∅ := by
  ext u
  simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, hA⟩, hS⟩
  have h1 := congrFun hS l.dirIdx
  rw [extSig_d0, siteStateSig_on_band1Line_eq st l (hAL hA)] at h1
  exact hb h1.symm

/-- Polymorphic `(D - 1)`-direction Band-1 product probability (avoids unfolding `certStageGrid` in proofs). -/
noncomputable def otherBand1SigProbStepGen (stageFn valFn : ℕ → ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (σ' : OtherSig d₀) : ℝ :=
  ∏ d' : OtherDir d₀,
    if σ' d' then band1Beta1StepGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1)
    else band1Beta0StepGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1)

/-- Exact `(D - 1)`-direction Band-1 product probability `∏_{d' ≠ d₀} β_{d'}^{(σ'(d'))}(t_k, c)`. -/
noncomputable def otherBand1SigProbStep {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) (σ' : OtherSig d₀) : ℝ :=
  otherBand1SigProbStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) d₀ M_dir n k c σ'

lemma otherBand1SigProbStep_zero {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) (M_dir n : ℕ)
    (c : PaperRefinedCell R0) (σ' : OtherSig d₀) :
    otherBand1SigProbStep d₀ M_dir n 0 c σ' = if σ' = (fun _ => false) then (1 : ℝ) else 0 := by
  unfold otherBand1SigProbStep otherBand1SigProbStepGen band1Beta1StepGen band1Beta0StepGen
  simp_rw [band1CumLoadStepGen_zero, band1ParamOfLoad_zero]
  have hB0 : beta0Of 0 = 1 := by unfold beta0Of; simp
  have hB1 : beta1Of 0 = 0 := by unfold beta1Of; simp
  simp_rw [hB0, hB1]
  by_cases hAll : σ' = (fun _ => false)
  · rw [ite_eq_left_iff.mpr fun h => absurd hAll h]
    exact Finset.prod_eq_one fun d' _ => by rw [hAll]; simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hAll]
    have hEx : ∃ d' : OtherDir d₀, σ' d' = true := by
      by_contra hNo; apply hAll; funext d'
      cases hd : σ' d' with
      | false => rfl
      | true => exact (hNo ⟨d', hd⟩).elim
    rcases hEx with ⟨d', hd'⟩
    exact Finset.prod_eq_zero (Finset.mem_univ d') (by simp [hd'])

/-- Exact partition of unity across all `2^{D-1}` signatures:
    `(∑ σ', otherBand1SigProbStep d₀ k c σ') * β_{d₀}(k, c) = ∏_d β_d(k, c)`! -/
theorem sum_otherBand1SigProbStep_mul_beta_eq {R0 : ℕ} (d₀ : PaperBand1DirIdx R0) (M_dir n k : ℕ)
    (c : PaperRefinedCell R0) :
    (∑ σ' : OtherSig d₀, otherBand1SigProbStep d₀ M_dir n k c σ') *
      band1BetaTotStep M_dir n k d₀.1 (c.band1Band d₀) =
    ∏ d : PaperBand1DirIdx R0, band1BetaTotStep M_dir n k d.1 (c.band1Band d) := by
  have hSum : (∑ σ' : OtherSig d₀, otherBand1SigProbStep d₀ M_dir n k c σ') =
      ∏ d' : OtherDir d₀, band1BetaTotStep M_dir n k d'.1.1 (c.band1Band d'.1) := by
    unfold otherBand1SigProbStep otherBand1SigProbStepGen
    rw [sum_boolFun_prod (fun (d' : OtherDir d₀) (b : Bool) =>
      if b then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d'.1.1 (c.band1Band d'.1)
      else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        (certStageOfStep n) M_dir n k d'.1.1 (c.band1Band d'.1))]
    refine Finset.prod_congr rfl fun d' _ => ?_
    simp only [↓reduceIte, Bool.false_eq_true]
    unfold band1BetaTotStep band1BetaTotStepGen band1Beta1StepGen band1Beta0StepGen beta1Of beta0Of betaTotOf
    ring
  rw [hSum, mul_comm]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (PaperBand1DirIdx R0))
    (fun d => band1BetaTotStep M_dir n k d.1 (c.band1Band d)) (Finset.mem_univ d₀)]
  congr 1
  refine Finset.prod_bij (fun (d' : OtherDir d₀) _ => d'.1) ?_ ?_ ?_ ?_
  · intro d' _; exact Finset.mem_erase.mpr ⟨d'.2, Finset.mem_univ _⟩
  · intro d₁ _ d₂ _ h; exact Subtype.ext h
  · intro d hd; exact ⟨⟨d, (Finset.mem_erase.mp hd).1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private lemma metzlerOp_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (κ : ℝ) (f : (ι → Bool) → ℝ) (σ : ι → Bool) :
    metzlerOp r (fun τ => κ * f τ) σ = κ * metzlerOp r f σ := by
  unfold metzlerOp
  have hS : (∑ d : ι, if σ d = true then r d * (κ * f (Function.update σ d false)) else 0) =
      κ * ∑ d : ι, if σ d = true then r d * f (Function.update σ d false) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
  rw [hS]; ring

private lemma prod_metzlerOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rC f0 f1 : ι → ℝ) (σ : ι → Bool) :
    let a := fun d => if σ d = true then f1 d else f0 d
    let linD := fun d => if σ d = true then rC d * f0 d - rC d * f1 d else -(rC d * f0 d)
    metzlerOp rC (fun τ => ∏ d : ι, if τ d = true then f1 d else f0 d) σ =
      (∏ d : ι, a d) + ∑ d : ι, linD d * ∏ d' ∈ Finset.univ.erase d, a d' := by
  intro a linD
  unfold metzlerOp
  rw [sub_mul, one_mul, Finset.sum_mul]
  have hTerm : ∀ d : ι,
      (if σ d = true then rC d * (∏ d' : ι, if Function.update σ d false d' = true then f1 d' else f0 d') else 0) -
        rC d * (∏ d' : ι, a d') =
      linD d * ∏ d' ∈ Finset.univ.erase d, a d' := fun d => by
    have hSplit := (Finset.mul_prod_erase (Finset.univ : Finset ι) a (Finset.mem_univ d)).symm
    cases hσ : σ d
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte, zero_sub, linD]; rw [hSplit]
      dsimp only [a]; simp only [hσ, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [hσ, ↓reduceIte, linD]
      have hUpd : (∏ d' : ι, if Function.update σ d false d' = true then f1 d' else f0 d') =
          f0 d * ∏ d' ∈ Finset.univ.erase d, a d' := by
        rw [← Finset.mul_prod_erase (Finset.univ : Finset ι) _ (Finset.mem_univ d)]
        simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun d' hd' => ?_
        have hNe : d' ≠ d := (Finset.mem_erase.mp hd').1
        simp only [Function.update_of_ne hNe, a]
      rw [hUpd, hSplit]; dsimp only [a]; simp only [hσ, ↓reduceIte]; ring
  have hSumSub : (∑ d : ι,
        (if σ d = true then rC d * (∏ d' : ι, if Function.update σ d false d' = true then f1 d' else f0 d') else 0)) -
      (∑ d : ι, rC d * ∏ d' : ι, a d') =
      ∑ d : ι, linD d * ∏ d' ∈ Finset.univ.erase d, a d' := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun d _ => hTerm d
  linarith only [hSumSub]

private lemma prod_euler_err_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rC f0 f1 f0Next f1Next : ι → ℝ) (σ : ι → Bool) {e1 stepB : ℝ} (hStNN : 0 ≤ stepB)
    (hEach : ∀ d : ι,
      let a := if σ d = true then f1 d else f0 d
      let aNext := if σ d = true then f1Next d else f0Next d
      let δ := aNext - a
      let linD := if σ d = true then rC d * f0 d - rC d * f1 d else -(rC d * f0 d)
      |a| ≤ 1 ∧ |a + δ| ≤ 1 ∧ |δ - linD| ≤ e1 ∧ |δ| ≤ stepB) :
    |(∏ d : ι, if σ d = true then f1Next d else f0Next d) -
      metzlerOp rC (fun τ => ∏ d : ι, if τ d = true then f1 d else f0 d) σ| ≤
      (Fintype.card ι : ℝ) * e1 + ((Fintype.card ι : ℝ) * stepB) ^ 2 := by
  let a : ι → ℝ := fun d => if σ d = true then f1 d else f0 d
  let aNext : ι → ℝ := fun d => if σ d = true then f1Next d else f0Next d
  let δ : ι → ℝ := fun d => aNext d - a d
  let linD : ι → ℝ := fun d => if σ d = true then rC d * f0 d - rC d * f1 d else -(rC d * f0 d)
  let D_card : ℝ := (Fintype.card ι : ℝ)
  have hMetEq := prod_metzlerOp_eq rC f0 f1 σ
  have hProdNext : (∏ d : ι, if σ d = true then f1Next d else f0Next d) = ∏ d : ι, (a d + δ d) :=
    Finset.prod_congr rfl fun d _ => by dsimp only [a, aNext, δ]; ring
  rw [hProdNext, hMetEq]
  have hDecomp : (∏ d : ι, (a d + δ d)) - ((∏ d : ι, a d) +
      ∑ d : ι, linD d * ∏ d' ∈ Finset.univ.erase d, a d') =
      ((∏ d : ι, (a d + δ d)) - (∏ d : ι, a d) -
        ∑ d : ι, δ d * ∏ d' ∈ Finset.univ.erase d, a d') +
      ∑ d : ι, (δ d - linD d) * ∏ d' ∈ Finset.univ.erase d, a d' := by
    have hS : (∑ d : ι, δ d * ∏ d' ∈ Finset.univ.erase d, a d') -
        (∑ d : ι, linD d * ∏ d' ∈ Finset.univ.erase d, a d') =
        ∑ d : ι, (δ d - linD d) * ∏ d' ∈ Finset.univ.erase d, a d' := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith only [hS]
  rw [hDecomp]
  have hQuad := abs_prod_linear_err_le (Finset.univ : Finset ι) a δ
    (fun d _ => (hEach d).1) (fun d _ => (hEach d).2.1)
  have hQ2 : (∑ d : ι, |δ d| * ∑ d' ∈ Finset.univ.erase d, |δ d'|) ≤ (D_card * stepB) ^ 2 := by
    calc _ ≤ ∑ _d : ι, (stepB * (D_card * stepB)) := by
          refine Finset.sum_le_sum fun d _ => mul_le_mul (hEach d).2.2.2 ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hStNN
          calc ∑ d' ∈ Finset.univ.erase d, |δ d'| ≤ ∑ d' : ι, |δ d'| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _)
            _ ≤ ∑ _d' : ι, stepB := Finset.sum_le_sum fun d' _ => (hEach d').2.2.2
            _ = D_card * stepB := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (D_card * stepB) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hLin : |∑ d : ι, (δ d - linD d) * ∏ d' ∈ Finset.univ.erase d, a d'| ≤ D_card * e1 := by
    calc _ ≤ ∑ d : ι, |(δ d - linD d) * ∏ d' ∈ Finset.univ.erase d, a d'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d : ι, e1 := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul, Finset.abs_prod]
          have hP1 : (∏ d' ∈ Finset.univ.erase d, |a d'|) ≤ 1 := by
            have hInd : ∀ s : Finset ι, (∏ d' ∈ s, |a d'|) ≤ 1 := fun s => by
              induction s using Finset.induction_on with
              | empty => simp
              | insert x s hx ih =>
                rw [Finset.prod_insert hx]
                exact mul_le_one₀ (hEach x).1 (Finset.prod_nonneg fun _ _ => abs_nonneg _) ih
            exact hInd (Finset.univ.erase d)
          exact le_trans (mul_le_of_le_one_right (abs_nonneg _) hP1) (hEach d).2.2.1
      _ = D_card * e1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_trans (abs_add_le _ _) (by linarith only [hQuad, hQ2, hLin])

private lemma sum_extSig_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (d₀ : ι)
    (ext : Bool → ({d : ι // d ≠ d₀} → Bool) → (ι → Bool))
    (hExt0 : ∀ b τ', ext b τ' d₀ = b)
    (hExtO : ∀ b τ' (d' : {d : ι // d ≠ d₀}), ext b τ' d'.1 = τ' d')
    (f : (ι → Bool) → ℝ) :
    (∑ σ' : {d : ι // d ≠ d₀} → Bool, (f (ext false σ') + f (ext true σ'))) =
      ∑ σ : ι → Bool, f σ := by
  rw [Finset.sum_add_distrib]
  have hPart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → Bool))
    (fun σ => σ d₀ = false) f).symm
  rw [hPart]; congr 1
  · exact Finset.sum_bij (fun σ' _ => ext false σ')
      (fun σ' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hExt0 _ _⟩)
      (fun σ₁ _ σ₂ _ h => funext fun d' => by have := congrFun h d'.1; rwa [hExtO, hExtO] at this)
      (fun σ hσ => ⟨fun d' => σ d'.1, Finset.mem_univ _, funext fun d => by
        by_cases hd : d = d₀
        · subst hd; rw [hExt0]; exact (Finset.mem_filter.mp hσ).2.symm
        · exact hExtO false (fun d' => σ d'.1) ⟨d, hd⟩⟩)
      (fun _ _ => rfl)
  · exact Finset.sum_bij (fun σ' _ => ext true σ')
      (fun σ' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hExt0]; decide⟩)
      (fun σ₁ _ σ₂ _ h => funext fun d' => by have := congrFun h d'.1; rwa [hExtO, hExtO] at this)
      (fun σ hσ => ⟨fun d' => σ d'.1, Finset.mem_univ _, funext fun d => by
        by_cases hd : d = d₀
        · subst hd; rw [hExt0]
          have hNF := (Finset.mem_filter.mp hσ).2
          cases hb : σ d
          · exact (hNF hb).elim
          · rfl
        · exact hExtO true (fun d' => σ d'.1) ⟨d, hd⟩⟩)
      (fun _ _ => rfl)

private lemma fullThreeBandTrans_step_lineState {n : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (j : ℕ) (st next : FullProcessState n L_idx)
    (hPos : 0 < fullThreeBandTrans spec j st next) (l : L_idx) :
    (st.lineState l).1 ≤ (next.lineState l).1 ∧
    (next.lineState l).1 ≤ (bumpLineState (st.lineState l)).1 := by
  have hBumpGe : (st.lineState l).1 ≤ (bumpLineState (st.lineState l)).1 := by
    rcases st.lineState l with ⟨v, hv⟩
    unfold bumpLineState; dsimp only; split_ifs <;> (simp only [Fin.val_mk]; omega)
  unfold fullThreeBandTrans at hPos
  by_cases hAb : st.aborted = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hAb h] at hPos
    by_cases hEq : next = st
    · rw [hEq]; exact ⟨le_rfl, hBumpGe⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hEq] at hPos; exact absurd hPos (lt_irrefl 0)
  · rw [ite_eq_right_iff.mpr fun h => absurd h hAb] at hPos
    by_contra hBad
    have hZero : (∑ c ∈ spec.A_cur j, spec.pCell j c *
        (let Vc := st.openSet ∩ spec.cellPts c
         if Vc.card = 0 then
           if next = { placed := st.placed, openSet := st.openSet, lineState := st.lineState, aborted := true }
           then (1 : ℝ) else 0
         else
           (1 / (Vc.card : ℝ)) * ∑ w ∈ Vc,
             ∑ virtCoins : L_idx → Bool, bernWeight (pVirtOfState spec j st) virtCoins *
               ∑ thinCoins : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j st) thinCoins *
                 (if next = stepFromCoins spec.linePts st w virtCoins thinCoins then (1 : ℝ) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [mul_eq_zero]; right; dsimp only
      by_cases hEmpty : (st.openSet ∩ spec.cellPts c).card = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd hEmpty h]
        rw [ite_eq_right_iff.mpr fun hEq => False.elim (by rw [hEq] at hBad; exact hBad ⟨le_rfl, hBumpGe⟩)]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hEmpty, mul_eq_zero]; right
        refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun vc _ => ?_
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun tc _ => ?_
        rw [ite_eq_right_iff.mpr fun hEq => False.elim (by
          apply hBad; rw [hEq]; unfold stepFromCoins; dsimp only
          split_ifs with h1 h2
          · exact (h1.2.1 h2).elim
          · exact ⟨hBumpGe, le_rfl⟩
          · exact ⟨hBumpGe, le_rfl⟩
          · exact ⟨le_rfl, hBumpGe⟩), mul_zero]
    linarith only [hPos, hZero]

private lemma markovPathSpace_step_lineState {n N : ℕ} {C L_idx : Type*} [Fintype L_idx]
    (spec : ThreeBandSpec n C L_idx) (ω : Fin (N + 1) → FullProcessState n L_idx)
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω)
    (j : Fin N) (l : L_idx) :
    ((ω j.castSucc).lineState l).1 ≤ ((ω j.succ).lineState l).1 ∧
    ((ω j.succ).lineState l).1 ≤ (bumpLineState ((ω j.castSucc).lineState l)).1 := by
  have hKPos : 0 < fullThreeBandTrans spec j.1 (ω j.castSucc) (ω j.succ) := by
    by_contra hLe
    have h0 : (fullThreeBandKernel spec).trans j.1 (ω j.castSucc) (ω j.succ) = 0 :=
      le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg j.1 _ _)
    have hProd0 : ∏ i : Fin N, (fullThreeBandKernel spec).trans i.1 (ω i.castSucc) (ω i.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0
    have hw0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n L_idx) N).prob ω = 0 := by
      change pathWeight (fullThreeBandKernel spec) (initFullState n L_idx) N ω = 0
      unfold pathWeight; rw [hProd0, mul_zero]
    linarith only [hPos, hw0]
  exact fullThreeBandTrans_step_lineState spec j.1 (ω j.castSucc) (ω j.succ) hKPos l

private lemma centeredTruncation_raw_bias_le_fiber {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (j : ℕ)
    (bad : Ω → Prop) (X : Ω → ℝ) (ω : Ω) (hGood : ¬ bad ω)
    {M : ℝ} (hBad : ∀ x, ℱ.hist j x = ℱ.hist j ω → bad x → |X x| ≤ M) :
    |centeredTruncation μ ℱ j bad X ω - (X ω - μ.condExp ℱ j X ω)| ≤
      M * μ.condExp ℱ j (badIndicator bad) ω := by
  rw [centeredTruncation_bias_eq_on_good μ ℱ j bad X ω hGood]
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · simp [FinProbSpace.condExp, hFib]
  · have hDen0 : 0 ≤ μ.fiberProb ℱ j ω :=
      Finset.sum_nonneg fun x _ => by split_ifs; exact μ.prob_nonneg x; exact le_rfl
    have hlo : (-M) * μ.condExp ℱ j (badIndicator bad) ω ≤ μ.condExp ℱ j (badPart bad X) ω := by
      rw [← μ.condExp_const_mul ℱ j (-M) (badIndicator bad) ω]
      unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
      apply div_le_div_of_nonneg_right _ hDen0
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hH
      · apply mul_le_mul_of_nonneg_left _ (μ.prob_nonneg x)
        by_cases hb : bad x
        · simpa [badIndicator, badPart, hb] using (abs_le.mp (hBad x hH hb)).1
        · simp [badIndicator, badPart, hb]
      · exact le_rfl
    have hhi : μ.condExp ℱ j (badPart bad X) ω ≤ M * μ.condExp ℱ j (badIndicator bad) ω := by
      rw [← μ.condExp_const_mul ℱ j M (badIndicator bad) ω]
      unfold FinProbSpace.condExp; rw [if_neg hFib, if_neg hFib]
      apply div_le_div_of_nonneg_right _ hDen0
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hH
      · apply mul_le_mul_of_nonneg_left _ (μ.prob_nonneg x)
        by_cases hb : bad x
        · simpa [badIndicator, badPart, hb] using (abs_le.mp (hBad x hH hb)).2
        · simp [badIndicator, badPart, hb]
      · exact le_rfl
    rw [neg_mul] at hlo
    exact abs_le.mpr ⟨hlo, hhi⟩

private lemma metzlerOp_extSig_cancel_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d₀ : ι) [DecidableEq {d : ι // d ≠ d₀}]
    (rC : ι → ℝ) (X : (ι → Bool) → ℝ) (Y : ({d : ι // d ≠ d₀} → Bool) → ℝ)
    (ext : Bool → ({d : ι // d ≠ d₀} → Bool) → (ι → Bool))
    (hExt0 : ∀ b τ', ext b τ' d₀ = b)
    (hExtO : ∀ b τ' (d' : {d : ι // d ≠ d₀}), ext b τ' d'.1 = τ' d')
    (hXT0 : ∀ τ', X (ext true τ') = 0)
    (hYF : ∀ τ', Y τ' = X (ext false τ'))
    (σ' : {d : ι // d ≠ d₀} → Bool) :
    (metzlerOp rC X (ext false σ') - X (ext false σ')) +
    (metzlerOp rC X (ext true σ') - X (ext true σ')) =
    metzlerOp (fun d' : {d : ι // d ≠ d₀} => rC d'.1) Y σ' - Y σ' := by
  unfold metzlerOp
  rw [hXT0 σ', sub_zero, ← hYF σ']
  have hSumR : (∑ d : ι, rC d) = rC d₀ + ∑ d' : {d : ι // d ≠ d₀}, rC d'.1 := by
    rw [← Finset.add_sum_erase Finset.univ rC (Finset.mem_univ d₀)]
    congr 1
    exact (Finset.sum_bij (fun (d' : {d : ι // d ≠ d₀}) _ => d'.1)
      (fun d' _ => Finset.mem_erase.mpr ⟨d'.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun d hd => ⟨⟨d, (Finset.mem_erase.mp hd).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  have hFlipF : (∑ d : ι,
      if ext false σ' d = true then rC d * X (Function.update (ext false σ') d false) else 0) =
      ∑ d' : {d : ι // d ≠ d₀},
        if σ' d' = true then rC d'.1 * Y (Function.update σ' d' false) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d₀), hExt0]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    exact (Finset.sum_bij (fun (d' : {d : ι // d ≠ d₀}) _ => d'.1)
      (fun d' _ => Finset.mem_erase.mpr ⟨d'.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun d hd => ⟨⟨d, (Finset.mem_erase.mp hd).1⟩, Finset.mem_univ _, rfl⟩)
      (fun d' _ => by
        rw [hExtO]
        by_cases hσ : σ' d' = true
        · simp only [hσ, ↓reduceIte, hYF]
          congr 2; funext x
          by_cases hx : x = d'.1
          · subst hx; simp only [Function.update, ↓reduceDIte, hExtO]
          · simp only [Function.update, hx, ↓reduceDIte]
            by_cases hx0 : x = d₀
            · subst hx0; rw [hExt0, hExt0]
            · rw [show ext false σ' x = σ' ⟨x, hx0⟩ from hExtO false σ' ⟨x, hx0⟩,
                  show ext false (Function.update σ' d' false) x = Function.update σ' d' false ⟨x, hx0⟩
                    from hExtO false _ ⟨x, hx0⟩]
              have hNeSub : (⟨x, hx0⟩ : {d : ι // d ≠ d₀}) ≠ d' := fun h => hx (congrArg Subtype.val h)
              simp only [Function.update, hNeSub, ↓reduceDIte]
        · simp [hσ])).symm
  have hFlipT : (∑ d : ι,
      if ext true σ' d = true then rC d * X (Function.update (ext true σ') d false) else 0) =
      rC d₀ * Y σ' := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d₀), hExt0,
        ite_eq_left_iff.mpr fun h => absurd rfl h]
    have hUpd0 : Function.update (ext true σ') d₀ false = ext false σ' := by
      funext x; by_cases hx : x = d₀
      · subst hx; simp only [Function.update, ↓reduceDIte, hExt0]
      · simp only [Function.update, hx, ↓reduceDIte]
        rw [show ext true σ' x = σ' ⟨x, hx⟩ from hExtO true σ' ⟨x, hx⟩,
            show ext false σ' x = σ' ⟨x, hx⟩ from hExtO false σ' ⟨x, hx⟩]
    have hRest0 : (∑ d ∈ Finset.univ.erase d₀,
        if ext true σ' d = true then rC d * X (Function.update (ext true σ') d false) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      split_ifs
      · have hUpdT : Function.update (ext true σ') d false =
            ext true (Function.update σ' ⟨d, (Finset.mem_erase.mp hd).1⟩ false) := by
          funext x; by_cases hx : x = d
          · subst hx
            rw [show ext true (Function.update σ' ⟨x, (Finset.mem_erase.mp hd).1⟩ false) x =
              Function.update σ' ⟨x, (Finset.mem_erase.mp hd).1⟩ false ⟨x, (Finset.mem_erase.mp hd).1⟩
                from hExtO true _ ⟨x, (Finset.mem_erase.mp hd).1⟩]
            simp only [Function.update, ↓reduceDIte]
          · simp only [Function.update, hx, ↓reduceDIte]
            by_cases hx0 : x = d₀
            · subst hx0; rw [hExt0, hExt0]
            · rw [show ext true σ' x = σ' ⟨x, hx0⟩ from hExtO true σ' ⟨x, hx0⟩,
                  show ext true (Function.update σ' ⟨d, _⟩ false) x =
                    Function.update σ' ⟨d, _⟩ false ⟨x, hx0⟩ from hExtO true _ ⟨x, hx0⟩]
              have hNeSub : (⟨x, hx0⟩ : {d : ι // d ≠ d₀}) ≠ ⟨d, (Finset.mem_erase.mp hd).1⟩ :=
                fun h => hx (congrArg Subtype.val h)
              simp only [Function.update, hNeSub, ↓reduceDIte]
        rw [hUpdT, hXT0, mul_zero]
      · rfl
    rw [hUpd0, ← hYF σ', hRest0, add_zero]
  rw [hFlipF, hFlipT, hSumR]; ring

private lemma metzlerOp_extSig_cancel_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d₀ : ι) [DecidableEq {d : ι // d ≠ d₀}]
    (rC : ι → ℝ) (X : (ι → Bool) → ℝ) (Y : ({d : ι // d ≠ d₀} → Bool) → ℝ)
    (ext : Bool → ({d : ι // d ≠ d₀} → Bool) → (ι → Bool))
    (hExt0 : ∀ b τ', ext b τ' d₀ = b)
    (hExtO : ∀ b τ' (d' : {d : ι // d ≠ d₀}), ext b τ' d'.1 = τ' d')
    (hXF0 : ∀ τ', X (ext false τ') = 0)
    (hYT : ∀ τ', Y τ' = X (ext true τ'))
    (σ' : {d : ι // d ≠ d₀} → Bool) :
    (metzlerOp rC X (ext true σ') - X (ext true σ')) + rC d₀ * Y σ' =
    metzlerOp (fun d' : {d : ι // d ≠ d₀} => rC d'.1) Y σ' - Y σ' := by
  unfold metzlerOp
  rw [← hYT σ']
  have hSumR : (∑ d : ι, rC d) = rC d₀ + ∑ d' : {d : ι // d ≠ d₀}, rC d'.1 := by
    rw [← Finset.add_sum_erase Finset.univ rC (Finset.mem_univ d₀)]
    congr 1
    exact (Finset.sum_bij (fun (d' : {d : ι // d ≠ d₀}) _ => d'.1)
      (fun d' _ => Finset.mem_erase.mpr ⟨d'.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun d hd => ⟨⟨d, (Finset.mem_erase.mp hd).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  have hFlipT : (∑ d : ι,
      if ext true σ' d = true then rC d * X (Function.update (ext true σ') d false) else 0) =
      ∑ d' : {d : ι // d ≠ d₀},
        if σ' d' = true then rC d'.1 * Y (Function.update σ' d' false) else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d₀), hExt0,
        ite_eq_left_iff.mpr fun h => absurd rfl h]
    have hUpd0 : Function.update (ext true σ') d₀ false = ext false σ' := by
      funext x; by_cases hx : x = d₀
      · subst hx; simp only [Function.update, ↓reduceDIte, hExt0]
      · simp only [Function.update, hx, ↓reduceDIte]
        rw [show ext true σ' x = σ' ⟨x, hx⟩ from hExtO true σ' ⟨x, hx⟩,
            show ext false σ' x = σ' ⟨x, hx⟩ from hExtO false σ' ⟨x, hx⟩]
    rw [hUpd0, hXF0 σ', mul_zero, zero_add]
    exact (Finset.sum_bij (fun (d' : {d : ι // d ≠ d₀}) _ => d'.1)
      (fun d' _ => Finset.mem_erase.mpr ⟨d'.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun d hd => ⟨⟨d, (Finset.mem_erase.mp hd).1⟩, Finset.mem_univ _, rfl⟩)
      (fun d' _ => by
        rw [hExtO]
        by_cases hσ : σ' d' = true
        · simp only [hσ, ↓reduceIte, hYT]
          congr 2; funext x
          by_cases hx : x = d'.1
          · subst hx; simp only [Function.update, ↓reduceDIte, hExtO]
          · simp only [Function.update, hx, ↓reduceDIte]
            by_cases hx0 : x = d₀
            · subst hx0; rw [hExt0, hExt0]
            · rw [show ext true σ' x = σ' ⟨x, hx0⟩ from hExtO true σ' ⟨x, hx0⟩,
                  show ext true (Function.update σ' d' false) x = Function.update σ' d' false ⟨x, hx0⟩
                    from hExtO true _ ⟨x, hx0⟩]
              have hNeSub : (⟨x, hx0⟩ : {d : ι // d ≠ d₀}) ≠ d' := fun h => hx (congrArg Subtype.val h)
              simp only [Function.update, hNeSub, ↓reduceDIte]
        · simp [hσ])).symm
  rw [hFlipT, hSumR]; ring

/-- Polymorphic one-step Euler discretization error for `otherBand1SigProbStepGen` (0 `certStageGrid` unfolding!). -/
theorem otherBand1SigProbStepGen_euler_err (stageFn valFn : ℕ → ℕ → ℕ) (stageOfStep : ℕ → Fin 10594)
    {R0 M_dir n k : ℕ} (hn : 0 < n)
    (d₀ : PaperBand1DirIdx R0) (c : PaperRefinedCell R0) (σ' : OtherSig d₀)
    {c_cap L : ℝ} (hcPos : 0 < c_cap) (hLPos : 0 < L)
    (hCapNext : ∀ d : PaperBand1DirIdx R0,
      band1CumLoadStepGen stageFn valFn stageOfStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLe : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambdaGen stageFn valFn M_dir (stageOfStep k) d.1 (c.band1Band d) ≤ L) :
    let rC : OtherDir d₀ → ℝ := fun d' =>
      band1BlockTargetRateGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1)
    let D_card : ℝ := (Fintype.card (OtherDir d₀) : ℝ)
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    |otherBand1SigProbStepGen stageFn valFn stageOfStep d₀ M_dir n (k + 1) c σ' -
        metzlerOp rC (otherBand1SigProbStepGen stageFn valFn stageOfStep d₀ M_dir n k c) σ'| ≤
      D_card * e1 + (D_card * stepB) ^ 2 := by
  intro rC D_card e1 stepB
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let a : OtherDir d₀ → ℝ := fun d' =>
    if σ' d' then band1Beta1StepGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1)
    else band1Beta0StepGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1)
  let aNext : OtherDir d₀ → ℝ := fun d' =>
    if σ' d' then band1Beta1StepGen stageFn valFn stageOfStep M_dir n (k + 1) d'.1.1 (c.band1Band d'.1)
    else band1Beta0StepGen stageFn valFn stageOfStep M_dir n (k + 1) d'.1.1 (c.band1Band d'.1)
  let δ : OtherDir d₀ → ℝ := fun d' => aNext d' - a d'
  let linD : OtherDir d₀ → ℝ := fun d' =>
    if σ' d' then rC d' * band1Beta0StepGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1) - rC d' * a d'
    else -(rC d' * a d')
  have hB01 : ∀ u : ℝ, 0 ≤ u → 0 ≤ beta0Of u ∧ beta0Of u ≤ 1 ∧ 0 ≤ beta1Of u ∧ beta1Of u ≤ 1 := fun u hu => by
    have hE : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hu])
    have h1u : 1 + u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
    have hU : u * Real.exp (-u) ≤ 1 := by
      have hMul := mul_le_mul_of_nonneg_right h1u (Real.exp_pos (-u)).le
      have hInv : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hInv] at hMul
      have hE0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
      nlinarith only [hMul, hE0]
    unfold beta0Of beta1Of; exact ⟨(Real.exp_pos _).le, hE, mul_nonneg hu (Real.exp_pos _).le, hU⟩
  have hEach : ∀ d' : OtherDir d₀,
      |a d'| ≤ 1 ∧ |a d' + δ d'| ≤ 1 ∧ |δ d' - linD d'| ≤ e1 ∧ |δ d'| ≤ stepB := fun d' => by
    let Λk := band1CumLoadStepGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1)
    let Λ1 := band1CumLoadStepGen stageFn valFn stageOfStep M_dir n (k + 1) d'.1.1 (c.band1Band d'.1)
    let u := band1ParamOfLoad Λk
    let v := band1ParamOfLoad Λ1
    have hΛk0 : 0 ≤ Λk := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
    have hΛ1Le : Λ1 ≤ 2 - c_cap := hCapNext d'.1
    have hΔ : Λ1 - Λk = band1TildeLambdaGen stageFn valFn M_dir (stageOfStep k) d'.1.1 (c.band1Band d'.1) / (n : ℝ) := by
      dsimp only [Λ1, Λk]; unfold band1CumLoadStepGen
      rw [Finset.sum_range_succ, mul_add]; ring
    have hΔ0 : 0 ≤ Λ1 - Λk := by
      rw [hΔ]; exact div_nonneg (band1TildeLambdaGen_pos _ _ _ _ _ _).le hnPos.le
    have hΔLe : Λ1 - Λk ≤ L / (n : ℝ) := by rw [hΔ]; exact div_le_div_of_nonneg_right (hRateLe d'.1) hnPos.le
    have hΛkLt2 : Λk < 2 := by linarith only [hΔ0, hΛ1Le, hcPos]
    have hΛ1Lt2 : Λ1 < 2 := by linarith only [hΛ1Le, hcPos]
    have huSp := band1ParamOfLoad_spec hΛk0 hΛkLt2
    have hvSp := band1ParamOfLoad_spec (by linarith only [hΛk0, hΔ0]) hΛ1Lt2
    have huv : u ≤ v := by
      by_contra hNot; push Not at hNot
      have hLt := band1Cap_strictAntiOn hvSp.1 huSp.1 hNot
      have hU : band1Cap u = 2 - Λk := huSp.2
      have hV : band1Cap v = 2 - Λ1 := hvSp.2
      linarith only [hLt, hU, hV, hΔ0]
    have hCapV : c_cap ≤ band1Cap v := by rw [hvSp.2]; linarith only [hΛ1Le]
    have hCapDiff : band1Cap u - band1Cap v = Λ1 - Λk := by rw [huSp.2, hvSp.2]; ring
    have hRCEq : rC d' = (band1Cap u - band1Cap v) / betaTotOf u := by
      rw [hCapDiff, hΔ]; dsimp only [rC, u, Λk]
      unfold band1BlockTargetRateGen band1BetaTotStepGen
      have hPosU : betaTotOf (band1ParamOfLoad (band1CumLoadStepGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1))) ≠ 0 :=
        (betaTotOf_band1ParamOfLoad_pos _).ne'
      field_simp [hnPos.ne', hPosU]
    have hB0u := hB01 u huSp.1
    have hB0v := hB01 v hvSp.1
    have hRCLe : rC d' ≤ 2 * L / (c_cap * (n : ℝ)) := by
      have hCapU : c_cap ≤ band1Cap u := le_trans hCapV (by linarith only [hCapDiff, hΔ0])
      have hBetGe : c_cap / 2 ≤ betaTotOf u := by
        unfold band1Cap at hCapU; unfold betaTotOf beta0Of beta1Of at *; linarith only [hCapU, hB0u.2.2.1]
      rw [hRCEq, hCapDiff]
      calc (Λ1 - Λk) / betaTotOf u ≤ (L / (n : ℝ)) / (c_cap / 2) :=
            div_le_div₀ (by positivity) hΔLe (by positivity) hBetGe
        _ = 2 * L / (c_cap * (n : ℝ)) := by field_simp [hcPos.ne', hnPos.ne']
    have hRCNN : 0 ≤ rC d' := by rw [hRCEq, hCapDiff]; exact div_nonneg hΔ0 (betaTotOf_band1ParamOfLoad_pos _).le
    cases hσ : σ' d'
    · have haEq : a d' = beta0Of u := by dsimp only [a]; simp [hσ]; rfl
      have haNEq : aNext d' = beta0Of v := by dsimp only [aNext]; simp [hσ]; rfl
      have hErr0 := beta0_euler_error_load huSp.1 huv hcPos hCapV
      have hSubEq : δ d' - linD d' = beta0Of v - beta0Of u + (band1Cap u - band1Cap v) / (1 + u) := by
        dsimp only [δ, linD]; simp only [hσ, Bool.false_eq_true, ↓reduceIte]; rw [haEq, haNEq, hRCEq]
        unfold beta0Of betaTotOf; have hE : Real.exp (-u) ≠ 0 := (Real.exp_pos _).ne'
        have h1u : 1 + u ≠ 0 := by linarith only [huSp.1]
        field_simp [hE, h1u]; ring
      have hE1 : |δ d' - linD d'| ≤ e1 := by
        rw [hSubEq, abs_of_nonneg hErr0.1]
        have hSq : (band1Cap u - band1Cap v) ^ 2 ≤ (L / (n : ℝ)) ^ 2 := by
          rw [hCapDiff]; exact pow_le_pow_left₀ hΔ0 hΔLe 2
        calc _ ≤ 2 * (band1Cap u - band1Cap v) ^ 2 / c_cap := hErr0.2
          _ ≤ 2 * (L / (n : ℝ)) ^ 2 / c_cap := by
              exact div_le_div_of_nonneg_right (by linarith only [hSq]) hcPos.le
          _ ≤ e1 := by
              dsimp only [e1]
              have hNN : 0 ≤ (L / (n : ℝ)) ^ 2 / c_cap := by positivity
              have hEq4 : 4 * (L / (n : ℝ)) ^ 2 / c_cap - 2 * (L / (n : ℝ)) ^ 2 / c_cap =
                  2 * ((L / (n : ℝ)) ^ 2 / c_cap) := by ring
              linarith only [hNN, hEq4]
      have hLinBd : |linD d'| ≤ 2 * L / (c_cap * (n : ℝ)) := by
        dsimp only [linD]; simp only [hσ, Bool.false_eq_true, ↓reduceIte, abs_neg]
        rw [haEq, abs_mul, abs_of_nonneg hRCNN, abs_of_nonneg hB0u.1]
        exact le_trans (mul_le_of_le_one_right hRCNN hB0u.2.1) hRCLe
      refine ⟨by rw [haEq, abs_of_nonneg hB0u.1]; exact hB0u.2.1,
              by rw [show a d' + δ d' = aNext d' by dsimp only [δ]; ring, haNEq, abs_of_nonneg hB0v.1]; exact hB0v.2.1,
              hE1, by have := abs_add_le (δ d' - linD d') (linD d'); rw [sub_add_cancel] at this; dsimp only [stepB]; linarith only [this, hE1, hLinBd]⟩
    · have haEq : a d' = beta1Of u := by dsimp only [a]; simp [hσ]; rfl
      have haNEq : aNext d' = beta1Of v := by dsimp only [aNext]; simp [hσ]; rfl
      have hErr1 := beta1_euler_error_load huSp.1 huv hcPos hCapV
      have hSubEq : δ d' - linD d' = beta1Of v - beta1Of u - (rC d' * beta0Of u - rC d' * beta1Of u) := by
        dsimp only [δ, linD]; simp only [hσ, ↓reduceIte]; rw [haEq, haNEq]; rfl
      have hE1 : |δ d' - linD d'| ≤ e1 := by
        rw [hSubEq, hRCEq]
        have hSq : (band1Cap u - band1Cap v) ^ 2 ≤ (L / (n : ℝ)) ^ 2 := by
          rw [hCapDiff]; exact pow_le_pow_left₀ hΔ0 hΔLe 2
        exact le_trans hErr1 (div_le_div_of_nonneg_right (by linarith only [hSq]) hcPos.le)
      have hLinBd : |linD d'| ≤ 2 * L / (c_cap * (n : ℝ)) := by
        dsimp only [linD]; simp only [hσ, ↓reduceIte]; rw [haEq]
        have hEq : rC d' * beta0Of u - rC d' * beta1Of u = rC d' * (beta0Of u - beta1Of u) := by ring
        change |rC d' * beta0Of u - rC d' * beta1Of u| ≤ _
        rw [hEq, abs_mul, abs_of_nonneg hRCNN]
        have hDiff1 : |beta0Of u - beta1Of u| ≤ 1 := abs_le.mpr ⟨by linarith only [hB0u.1, hB0u.2.2.2], by linarith only [hB0u.2.1, hB0u.2.2.1]⟩
        exact le_trans (mul_le_of_le_one_right hRCNN hDiff1) hRCLe
      refine ⟨by rw [haEq, abs_of_nonneg hB0u.2.2.1]; exact hB0u.2.2.2,
              by rw [show a d' + δ d' = aNext d' by dsimp only [δ]; ring, haNEq, abs_of_nonneg hB0v.2.2.1]; exact hB0v.2.2.2,
              hE1, by have := abs_add_le (δ d' - linD d') (linD d'); rw [sub_add_cancel] at this; dsimp only [stepB]; linarith only [this, hE1, hLinBd]⟩
  have hStNN : 0 ≤ stepB := by dsimp only [stepB, e1]; positivity
  dsimp only [a, aNext, δ, linD] at hEach
  exact prod_euler_err_le rC
    (fun d' => band1Beta0StepGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1))
    (fun d' => band1Beta1StepGen stageFn valFn stageOfStep M_dir n k d'.1.1 (c.band1Band d'.1))
    (fun d' => band1Beta0StepGen stageFn valFn stageOfStep M_dir n (k + 1) d'.1.1 (c.band1Band d'.1))
    (fun d' => band1Beta1StepGen stageFn valFn stageOfStep M_dir n (k + 1) d'.1.1 (c.band1Band d'.1))
    σ' hStNN (fun d' => by cases hσ : σ' d' <;> simpa only [hσ, Bool.false_eq_true, ↓reduceIte] using hEach d')

/-- Exact one-step Euler discretization error for `otherBand1SigProbStep` (`O(D² / n²)`). -/
theorem otherBand1SigProbStep_euler_err {R0 M_dir n k : ℕ} (hn : 0 < n)
    (d₀ : PaperBand1DirIdx R0) (c : PaperRefinedCell R0) (σ' : OtherSig d₀)
    {c_cap L : ℝ} (hcPos : 0 < c_cap) (hLPos : 0 < L)
    (hCapNext : ∀ d : PaperBand1DirIdx R0,
      band1CumLoadStep M_dir n (k + 1) d.1 (c.band1Band d) ≤ 2 - c_cap)
    (hRateLe : ∀ d : PaperBand1DirIdx R0,
      band1TildeLambda M_dir (certStageOfStep n k) d.1 (c.band1Band d) ≤ L) :
    let rC : OtherDir d₀ → ℝ := fun d' => band1BlockTargetRate M_dir n k d'.1.1 (c.band1Band d'.1)
    let D_card : ℝ := (Fintype.card (OtherDir d₀) : ℝ)
    let e1 : ℝ := 4 * (L / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L / (c_cap * (n : ℝ)) + e1
    |otherBand1SigProbStep d₀ M_dir n (k + 1) c σ' -
        metzlerOp rC (otherBand1SigProbStep d₀ M_dir n k c) σ'| ≤
      D_card * e1 + (D_card * stepB) ^ 2 :=
  otherBand1SigProbStepGen_euler_err (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
    (certStageOfStep n) hn d₀ c σ' hcPos hLPos hCapNext hRateLe

/-- Band-1 line closure stopping rule: fires at the first step `k` where `st.lineState l = 2`. -/
def band1LineClosedRule {n N : ℕ} {L_idx : Type*} (l : L_idx) :
    FailureRule (FullProcessState n L_idx) N :=
  fun k pref => (pref (Fin.last k.1)).lineState l = 2

/-- **TRANSVERSALITY OF DISTINCT BAND-1 DIRECTIONS**:
    Any Band-1 line `l'` with `l'.dirIdx ≠ l.dirIdx` meets `l` in AT MOST ONE point! -/
lemma band1Line_otherDir_inter_le_one {n R0 : ℕ}
    (l l' : PaperBand1LineIdx n R0) (hNe : l'.dirIdx ≠ l.dirIdx) :
    (@latticeLinePts n l'.dir l'.toLatticeIntercept ∩ @latticeLinePts n l.dir l.toLatticeIntercept).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
  rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
  have hpL1 := (Finset.mem_filter.mp hp1).2
  have hqL1 := (Finset.mem_filter.mp hq1).2
  have hpL2 := (Finset.mem_filter.mp hp2).2
  have hqL2 := (Finset.mem_filter.mp hq2).2
  have hDetNe : det2 l'.dir l.dir ≠ 0 := by
    intro hDet0
    -- Distinct canonical primitive Band-1 directions have nonzero determinant!
    have hP1 := paperBand1Dir_isPrimitiveVec l'.dirIdx
    have hP2 := paperBand1Dir_isPrimitiveVec l.dirIdx
    have hEqDir : l'.dir = l.dir := by
      have hDet' : det2 l.dir l'.dir = 0 := by unfold det2 at hDet0 ⊢; linarith only [hDet0]
      have hParEx : ∃ t : ℤ, (t * l.dir.1, t * l.dir.2) = l'.dir :=
        ⟨_, primitive_det_zero_int_line_param hP2 hDet'⟩
      rcases hParEx with ⟨t, ht⟩
      have hMul1 : l'.dir.1 = t * l.dir.1 := (congrArg Prod.fst ht).symm
      have hMul2 : l'.dir.2 = t * l.dir.2 := (congrArg Prod.snd ht).symm
      have htAbs : t.natAbs = 1 := by
        have hG : Nat.gcd l'.dir.1.natAbs l'.dir.2.natAbs = 1 := hP1
        have hP2' : Nat.gcd l.dir.1.natAbs l.dir.2.natAbs = 1 := hP2
        rw [hMul1, hMul2, Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left, hP2', mul_one] at hG
        exact hG
      have htSign : t = 1 ∨ t = -1 := by
        have h1 : t.natAbs = 1 := htAbs; omega
      have hPosSign : ∀ d : PaperBand1DirIdx R0, 0 < d.1.2 ∨ (d.1.2 = 0 ∧ 0 < d.1.1) := fun d => by
        rcases (Finset.mem_filter.mp d.2).2 with ⟨_, hEq | hEq⟩ | ⟨_, _, _, hCan⟩
        · rw [hEq]; exact Or.inr ⟨rfl, by omega⟩
        · rw [hEq]; exact Or.inl (by omega)
        · exact Or.inl hCan.1
      rcases htSign with rfl | rfl
      · exact Prod.ext (by linarith only [hMul1]) (by linarith only [hMul2])
      · exfalso
        have hC1 := hPosSign l'.dirIdx
        have hC2 := hPosSign l.dirIdx
        have hd1 : l'.dir = l'.dirIdx.1 := rfl
        have hd2 : l.dir = l.dirIdx.1 := rfl
        rw [hd1, hd2] at hMul1 hMul2
        rcases hC1 with h1 | ⟨h1, h2⟩ <;> rcases hC2 with h3 | ⟨h3, h4⟩ <;> omega
    exact hNe (Subtype.ext hEqDir)
  let dx : ℤ := (q.1 : ℤ) - (p.1 : ℤ)
  let dy : ℤ := (q.2 : ℤ) - (p.2 : ℤ)
  have hEq1 : l'.dir.1 * dy - l'.dir.2 * dx = 0 := by dsimp only [dx, dy]; linarith only [hpL1, hqL1]
  have hEq2 : l.dir.1 * dy - l.dir.2 * dx = 0 := by dsimp only [dx, dy]; linarith only [hpL2, hqL2]
  have hX0 : det2 l'.dir l.dir * dx = 0 := by
    have hId : det2 l'.dir l.dir * dx = l.dir.1 * (l'.dir.1 * dy - l'.dir.2 * dx) -
        l'.dir.1 * (l.dir.1 * dy - l.dir.2 * dx) := by unfold det2; ring
    rw [hId, hEq1, hEq2]; ring
  have hY0 : det2 l'.dir l.dir * dy = 0 := by
    have hId : det2 l'.dir l.dir * dy = l.dir.2 * (l'.dir.1 * dy - l'.dir.2 * dx) -
        l'.dir.2 * (l.dir.1 * dy - l.dir.2 * dx) := by unfold det2; ring
    rw [hId, hEq1, hEq2]; ring
  have hdx0 : dx = 0 := (mul_eq_zero.mp hX0).resolve_left hDetNe
  have hdy0 : dy = 0 := (mul_eq_zero.mp hY0).resolve_left hDetNe
  exact Prod.ext (Fin.ext (by dsimp only [dx] at hdx0; omega)) (Fin.ext (by dsimp only [dy] at hdy0; omega))

/-- Band-1 lines of directions `d' ≠ d₀` meeting `A`. -/
noncomputable def otherBand1LinesMeeting {n R0 : ℕ} (d₀ : PaperBand1DirIdx R0)
    (A : Finset (Fin n × Fin n)) : Finset (PaperBand1LineIdx n R0) :=
  (band1LinesMeeting (R0 := R0) A).filter fun l' => l'.dirIdx ≠ d₀

lemma card_otherBand1LinesMeeting_le {n R0 : ℕ} (d₀ : PaperBand1DirIdx R0) (A : Finset (Fin n × Fin n)) :
    (otherBand1LinesMeeting d₀ A).card ≤ Fintype.card (PaperBand1DirIdx R0) * A.card :=
  le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (card_band1LinesMeeting_subset_le A)

/-- **EXACT ONE-STEP JUMP BOUND FOR `otherStateLabeledOpenSet` ON `{next.lineState l < 2}`**:
    Because `d₀ = l.dirIdx` is omitted from `otherStateLabeledOpenSet` AND `next.lineState l < 2`,
    ONLY lines `l'` with `l'.dirIdx ≠ d₀` (each meeting `A ⊆ l` in `≤ 1` point!) can change `σ'`! -/
theorem stepFromCoins_otherStateLabeledOpenSet_card_diff_le {n R0 : ℕ}
    (st : FullProcessState n (PaperBand1LineIdx n R0))
    (l : PaperBand1LineIdx n R0) (A : Finset (Fin n × Fin n))
    (hAL : A ⊆ latticeLinePts l.dir l.toLatticeIntercept)
    (w : Fin n × Fin n) (virtCoins : PaperBand1LineIdx n R0 → Bool) (thinCoins : (Fin n × Fin n) → Bool)
    (σ' : OtherSig l.dirIdx)
    (hNotClose : ((stepFromCoins (fun l' : PaperBand1LineIdx n R0 =>
      latticeLinePts l'.dir l'.toLatticeIntercept) st w virtCoins thinCoins).lineState l).1 < 2) :
    let linePts := fun l' : PaperBand1LineIdx n R0 => latticeLinePts l'.dir l'.toLatticeIntercept
    let next := stepFromCoins linePts st w virtCoins thinCoins
    |((otherStateLabeledOpenSet next A l.dirIdx σ').card : ℝ) -
        ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ)| ≤
      (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) +
      (Fintype.card (OtherDir l.dirIdx) : ℝ) +
      bernHitCount (otherBand1LinesMeeting l.dirIdx A) virtCoins +
      bernHitCount (st.openSet ∩ A) thinCoins := by
  intro linePts next
  let E_geom : Finset (Fin n × Fin n) := (st.openSet ∩ A) ∩ geometricBlocked st.placed w
  let E_realB1 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (OtherDir l.dirIdx)).biUnion fun d' =>
      linePts (band1LineOfPtDir d'.1 w) ∩ A
  let E_virt : Finset (Fin n × Fin n) :=
    ((otherBand1LinesMeeting l.dirIdx A).filter (fun l' => virtCoins l' = true)).biUnion fun l' =>
      linePts l' ∩ A
  let E_thin : Finset (Fin n × Fin n) :=
    (st.openSet ∩ A).filter (fun v => thinCoins v = true)
  have hSub :
      (otherStateLabeledOpenSet next A l.dirIdx σ' \ otherStateLabeledOpenSet st A l.dirIdx σ') ∪
      (otherStateLabeledOpenSet st A l.dirIdx σ' \ otherStateLabeledOpenSet next A l.dirIdx σ') ⊆
      E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin := by
    intro v hv
    have hvOpenA : v ∈ st.openSet ∩ A := by
      rcases Finset.mem_union.mp hv with h1 | h2
      · have hMem := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        rcases Finset.mem_inter.mp hMem with ⟨hvNextOpen, hvA⟩
        have hvStOpen : v ∈ st.openSet := by
          change v ∈ (stepFromCoins linePts st w virtCoins thinCoins).openSet at hvNextOpen
          unfold stepFromCoins at hvNextOpen
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvNextOpen).1).1
        exact Finset.mem_inter.mpr ⟨hvStOpen, hvA⟩
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hvOpenA).2
    by_contra hNotIn
    have hNotGeom : v ∉ geometricBlocked st.placed w := fun hG =>
      hNotIn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hvOpenA, hG⟩))))
    have hNotRealO : ∀ l' : PaperBand1LineIdx n R0, l'.dirIdx ≠ l.dirIdx → ¬ (w ∈ linePts l' ∧ v ∈ linePts l') := by
      intro l' hNe ⟨hwl', hvl'⟩
      apply hNotIn
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      have hlEq : l' = band1LineOfPtDir l'.dirIdx w :=
        (mem_latticeLinePts_iff_eq_band1LineOfPtDir l' w).mp hwl'
      refine Finset.mem_biUnion.mpr ⟨⟨l'.dirIdx, hNe⟩, Finset.mem_univ _, ?_⟩
      dsimp only; rw [← hlEq]; exact Finset.mem_inter.mpr ⟨hvl', hvA⟩
    have hNotVirtO : ∀ l' : PaperBand1LineIdx n R0, l'.dirIdx ≠ l.dirIdx → ¬ (virtCoins l' = true ∧ v ∈ linePts l') := by
      intro l' hNe ⟨hvC, hvl'⟩
      apply hNotIn
      apply Finset.mem_union_left; apply Finset.mem_union_right
      have hlMeet : l' ∈ otherBand1LinesMeeting l.dirIdx A :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ l', ⟨v, Finset.mem_inter.mpr ⟨hvl', hvA⟩⟩⟩, hNe⟩
      refine Finset.mem_biUnion.mpr ⟨l', Finset.mem_filter.mpr ⟨hlMeet, hvC⟩, Finset.mem_inter.mpr ⟨hvl', hvA⟩⟩
    have hNotThin : thinCoins v = false := by
      cases ht : thinCoins v
      · rfl
      · exfalso; exact hNotIn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvOpenA, ht⟩))
    -- Because `next.lineState l < 2`, `l` itself did NOT close at this step!
    have hLNoRealClose : ¬ (w ∈ linePts l ∧ st.lineState l = 1) := fun ⟨hwl, hst1⟩ => by
      have hNext2 : next.lineState l = 2 := by
        change (stepFromCoins linePts st w virtCoins thinCoins).lineState l = 2
        unfold stepFromCoins; dsimp only
        rw [ite_eq_right_iff.mpr (fun h => (h.2.1 hwl).elim), ite_eq_left_iff.mpr (fun h => absurd hwl h), hst1]
        rfl
      rw [hNext2] at hNotClose; exact lt_irrefl 2 hNotClose
    have hLNoVirtClose : ¬ (((st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true) ∧
        (if (st.lineState l).1 < 2 ∧ w ∉ linePts l ∧ virtCoins l = true then
          bumpLineState (if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l)
         else if w ∈ linePts l then bumpLineState (st.lineState l) else st.lineState l) = 2) := fun ⟨_, hEq2⟩ => by
      have hNext2 : next.lineState l = 2 := hEq2
      rw [hNext2] at hNotClose; exact lt_irrefl 2 hNotClose
    have hvNextOpen : v ∈ next.openSet := by
      change v ∈ (stepFromCoins linePts st w virtCoins thinCoins).openSet
      unfold stepFromCoins; dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hvOpenA).1, ?_⟩, hNotThin⟩
      intro hDel
      rcases Finset.mem_union.mp hDel with hGR | hV
      · rcases Finset.mem_union.mp hGR with hG | hR
        · exact hNotGeom hG
        · rcases Finset.mem_biUnion.mp hR with ⟨l', _, hMem⟩
          by_cases hCond : w ∈ linePts l' ∧ st.lineState l' = 1
          · rw [ite_eq_left_iff.mpr (fun h => absurd hCond h)] at hMem
            by_cases hDir : l'.dirIdx = l.dirIdx
            · have hl'Eq : l' = l := by
                have h1 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l' v).mp hMem
                have h2 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l v).mp (hAL hvA)
                rw [h1, h2, hDir]
              subst hl'Eq; exact hLNoRealClose hCond
            · exact hNotRealO l' hDir ⟨hCond.1, hMem⟩
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hCond)] at hMem
            exact Finset.notMem_empty v hMem
      · rcases Finset.mem_biUnion.mp hV with ⟨l', _, hMem⟩
        by_cases hCond : ((st.lineState l').1 < 2 ∧ w ∉ linePts l' ∧ virtCoins l' = true) ∧
            (if (st.lineState l').1 < 2 ∧ w ∉ linePts l' ∧ virtCoins l' = true then
              bumpLineState (if w ∈ linePts l' then bumpLineState (st.lineState l') else st.lineState l')
             else if w ∈ linePts l' then bumpLineState (st.lineState l') else st.lineState l') = 2
        · rw [ite_eq_left_iff.mpr (fun h => absurd hCond h)] at hMem
          by_cases hDir : l'.dirIdx = l.dirIdx
          · have hl'Eq : l' = l := by
              have h1 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l' v).mp hMem
              have h2 := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l v).mp (hAL hvA)
              rw [h1, h2, hDir]
            subst hl'Eq; exact hLNoVirtClose hCond
          · exact hNotVirtO l' hDir ⟨hCond.1.2.2, hMem⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hCond)] at hMem
          exact Finset.notMem_empty v hMem
    have hSigEq : restrictSig l.dirIdx (siteStateSig next v) = restrictSig l.dirIdx (siteStateSig st v) := by
      funext d'
      unfold restrictSig siteStateSig
      let l' := band1LineOfPtDir d'.1 v
      have hvL' : v ∈ linePts l' := mem_latticeLinePts_band1LineOfPtDir d'.1 v
      have hl'Dir : l'.dirIdx ≠ l.dirIdx := by
        dsimp only [l']; rw [band1LineOfPtDir_dirIdx]; exact d'.2
      have hwNL' : w ∉ linePts l' := fun hw => hNotRealO l' hl'Dir ⟨hw, hvL'⟩
      have hvcF : virtCoins l' = false := by
        cases hvc : virtCoins l'
        · rfl
        · exact (hNotVirtO l' hl'Dir ⟨hvc, hvL'⟩).elim
      have hLsEq : next.lineState l' = st.lineState l' := by
        change (stepFromCoins linePts st w virtCoins thinCoins).lineState l' = _
        unfold stepFromCoins; dsimp only; simp [hwNL', hvcF]
      rw [hLsEq]
    have hIff : v ∈ otherStateLabeledOpenSet next A l.dirIdx σ' ↔
        v ∈ otherStateLabeledOpenSet st A l.dirIdx σ' := by
      unfold otherStateLabeledOpenSet
      simp only [Finset.mem_filter, Finset.mem_inter, hvNextOpen, (Finset.mem_inter.mp hvOpenA).1,
        hvA, true_and, hSigEq]
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 (hIff.mp (Finset.mem_sdiff.mp h1).1)
    · exact (Finset.mem_sdiff.mp h2).2 (hIff.mpr (Finset.mem_sdiff.mp h2).1)
  have hDiffLe : |((otherStateLabeledOpenSet next A l.dirIdx σ').card : ℝ) -
      ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ)| ≤
      (((otherStateLabeledOpenSet next A l.dirIdx σ' \ otherStateLabeledOpenSet st A l.dirIdx σ') ∪
        (otherStateLabeledOpenSet st A l.dirIdx σ' \ otherStateLabeledOpenSet next A l.dirIdx σ')).card : ℝ) := by
    have h1 : (otherStateLabeledOpenSet next A l.dirIdx σ').card ≤ (otherStateLabeledOpenSet st A l.dirIdx σ').card +
        (otherStateLabeledOpenSet next A l.dirIdx σ' \ otherStateLabeledOpenSet st A l.dirIdx σ').card := by
      have hS : otherStateLabeledOpenSet next A l.dirIdx σ' ⊆ otherStateLabeledOpenSet st A l.dirIdx σ' ∪
          (otherStateLabeledOpenSet next A l.dirIdx σ' \ otherStateLabeledOpenSet st A l.dirIdx σ') := fun x hx => by
        by_cases h : x ∈ otherStateLabeledOpenSet st A l.dirIdx σ'
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact le_trans (Finset.card_le_card hS) (Finset.card_union_le _ _)
    have h2 : (otherStateLabeledOpenSet st A l.dirIdx σ').card ≤ (otherStateLabeledOpenSet next A l.dirIdx σ').card +
        (otherStateLabeledOpenSet st A l.dirIdx σ' \ otherStateLabeledOpenSet next A l.dirIdx σ').card := by
      have hS : otherStateLabeledOpenSet st A l.dirIdx σ' ⊆ otherStateLabeledOpenSet next A l.dirIdx σ' ∪
          (otherStateLabeledOpenSet st A l.dirIdx σ' \ otherStateLabeledOpenSet next A l.dirIdx σ') := fun x hx => by
        by_cases h : x ∈ otherStateLabeledOpenSet next A l.dirIdx σ'
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact le_trans (Finset.card_le_card hS) (Finset.card_union_le _ _)
    have hDisj : Disjoint (otherStateLabeledOpenSet next A l.dirIdx σ' \ otherStateLabeledOpenSet st A l.dirIdx σ')
        (otherStateLabeledOpenSet st A l.dirIdx σ' \ otherStateLabeledOpenSet next A l.dirIdx σ') :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [Finset.card_union_of_disjoint hDisj, Nat.cast_add, abs_le]
    have h1R : ((otherStateLabeledOpenSet next A l.dirIdx σ').card : ℝ) ≤
        ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) +
        ((otherStateLabeledOpenSet next A l.dirIdx σ' \ otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) := by exact_mod_cast h1
    have h2R : ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) ≤
        ((otherStateLabeledOpenSet next A l.dirIdx σ').card : ℝ) +
        ((otherStateLabeledOpenSet st A l.dirIdx σ' \ otherStateLabeledOpenSet next A l.dirIdx σ').card : ℝ) := by exact_mod_cast h2
    have hNN1 : (0 : ℝ) ≤ ((otherStateLabeledOpenSet next A l.dirIdx σ' \ otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) := Nat.cast_nonneg _
    have hNN2 : (0 : ℝ) ≤ ((otherStateLabeledOpenSet st A l.dirIdx σ' \ otherStateLabeledOpenSet next A l.dirIdx σ').card : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith only [h1R, h2R, hNN1, hNN2]
  have hU1 : (E_geom ∪ E_realB1 ∪ E_virt ∪ E_thin).card ≤
      E_geom.card + E_realB1.card + E_virt.card + E_thin.card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  have hInter1 : ∀ l' : PaperBand1LineIdx n R0, l'.dirIdx ≠ l.dirIdx → (linePts l' ∩ A).card ≤ 1 := fun l' hNe =>
    le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hAL)) (band1Line_otherDir_inter_le_one l l' hNe)
  have hRealBd : E_realB1.card ≤ Fintype.card (OtherDir l.dirIdx) := by
    calc E_realB1.card ≤ ∑ d' : OtherDir l.dirIdx, (linePts (band1LineOfPtDir d'.1 w) ∩ A).card := Finset.card_biUnion_le
      _ ≤ ∑ _d' : OtherDir l.dirIdx, 1 := Finset.sum_le_sum fun d' _ => hInter1 _ (by rw [band1LineOfPtDir_dirIdx]; exact d'.2)
      _ = Fintype.card (OtherDir l.dirIdx) := by simp
  have hVirtBd : (E_virt.card : ℝ) ≤ bernHitCount (otherBand1LinesMeeting l.dirIdx A) virtCoins := by
    have hNat : E_virt.card ≤ ((otherBand1LinesMeeting l.dirIdx A).filter (fun l' => virtCoins l' = true)).card := by
      calc E_virt.card ≤ ∑ l' ∈ (otherBand1LinesMeeting l.dirIdx A).filter (fun l' => virtCoins l' = true),
            (linePts l' ∩ A).card := Finset.card_biUnion_le
        _ ≤ ∑ _l' ∈ (otherBand1LinesMeeting l.dirIdx A).filter (fun l' => virtCoins l' = true), 1 :=
            Finset.sum_le_sum fun l' hl' => hInter1 l' (Finset.mem_filter.mp (Finset.mem_filter.mp hl').1).2
        _ = _ := by simp
    have hBern : bernHitCount (otherBand1LinesMeeting l.dirIdx A) virtCoins =
        (((otherBand1LinesMeeting l.dirIdx A).filter (fun l' => virtCoins l' = true)).card : ℝ) := by
      unfold bernHitCount bitReal; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hBern]; exact_mod_cast hNat
  have hThinEq : (E_thin.card : ℝ) = bernHitCount (st.openSet ∩ A) thinCoins := by
    unfold bernHitCount bitReal; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSubR : (((otherStateLabeledOpenSet next A l.dirIdx σ' \ otherStateLabeledOpenSet st A l.dirIdx σ') ∪
      (otherStateLabeledOpenSet st A l.dirIdx σ' \ otherStateLabeledOpenSet next A l.dirIdx σ')).card : ℝ) ≤
      (E_geom.card : ℝ) + (E_realB1.card : ℝ) + (E_virt.card : ℝ) + (E_thin.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hSub) hU1
  have hRealR : (E_realB1.card : ℝ) ≤ (Fintype.card (OtherDir l.dirIdx) : ℝ) := by exact_mod_cast hRealBd
  linarith only [hDiffLe, hSubR, hRealR, hVirtBd, hThinEq]

/-- Normalized `(D - 1)`-direction open count on `A ⊆ linePts l ∩ cellPts c`, frozen at `band1LineClosedRule l`
    (ZERO `(1 + h_bar)^j` rescaling needed!). -/
noncomputable def frozenOtherOpen {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (l : PaperBand1LineIdx n R0)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ' : OtherSig l.dirIdx) :
    ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ
  | 0, ω =>
      if h0 : 0 ≤ N then
        ((otherStateLabeledOpenSet (ω ⟨0, Nat.lt_succ_of_le h0⟩) A l.dirIdx σ').card : ℝ) /
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c
      else 0
  | j + 1, ω =>
      if hN : j + 1 ≤ N then
        if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω then
          ((otherStateLabeledOpenSet (ω ⟨j + 1, Nat.lt_succ_of_le hN⟩) A l.dirIdx σ').card : ℝ) /
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
        else
          frozenOtherOpen hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω
      else
        frozenOtherOpen hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω

lemma frozenOtherOpen_eq_of_lt {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (l : PaperBand1LineIdx n R0)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ' : OtherSig l.dirIdx)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) :
    ∀ k : ℕ, (hk : k ≤ N) → k < prefixStop (band1LineClosedRule (N := N) l) ω →
      frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' k ω =
        ((otherStateLabeledOpenSet (ω ⟨k, Nat.lt_succ_of_le hk⟩) A l.dirIdx σ').card : ℝ) /
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c
  | 0, hk, _ => by unfold frozenOtherOpen; simp only [hk, ↓reduceDIte]
  | j + 1, hk, hLt => by
      unfold frozenOtherOpen
      simp only [hk, ↓reduceDIte, hLt, ↓reduceIte]

lemma frozenOtherOpen_eq_of_not_lt {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (l : PaperBand1LineIdx n R0)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ' : OtherSig l.dirIdx)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) (j : ℕ)
    (hNotLt : ¬ (j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω)) :
    frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' (j + 1) ω =
      frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω := by
  by_cases hN : j + 1 ≤ N
  · change (if hN' : j + 1 ≤ N then if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω then _
      else frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω
      else frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω) = _
    simp only [hN, ↓reduceDIte, hNotLt, ↓reduceIte]
  · change (if hN' : j + 1 ≤ N then if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω then _
      else frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω
      else frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω) = _
    simp only [hN, ↓reduceDIte]

lemma frozenOtherOpen_isMeasurable {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (l : PaperBand1LineIdx n R0)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ' : OtherSig l.dirIdx) :
    ∀ k ≤ N, IsMeasurable (pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N) k
      (frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' k)
  | 0, _, ω₁, ω₂, hEq => by
      have h0 := agree_of_pathFiltration_eq (Nat.zero_le N) hEq ⟨0, Nat.zero_lt_succ N⟩ le_rfl
      unfold frozenOtherOpen
      simp only [Nat.zero_le, ↓reduceDIte]
      rw [h0]
  | j + 1, hj1, ω₁, ω₂, hEq => by
      have hPrev := frozenOtherOpen_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j (Nat.le_of_succ_le hj1)
      have hAt := agree_of_pathFiltration_eq hj1 hEq ⟨j + 1, Nat.lt_succ_of_le hj1⟩ le_rfl
      have hIff : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω₁ ↔
          j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω₂ := by
        have hLe := decide_eq_decide.mp (prefixStop_le_isMeasurable hj1 (band1LineClosedRule (N := N) l) ω₁ ω₂ hEq)
        omega
      unfold frozenOtherOpen
      simp only [hj1, ↓reduceDIte]
      by_cases hLt : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω₁
      · rw [ite_eq_left_iff.mpr fun h => absurd hLt h, ite_eq_left_iff.mpr fun h => absurd (hIff.mp hLt) h, hAt]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hLt, ite_eq_right_iff.mpr fun h => absurd h (mt hIff.mpr hLt)]
        exact isMeasurable_mono (Nat.le_succ j) hPrev ω₁ ω₂ hEq

/-- One-step increment of `frozenOtherOpen`. -/
noncomputable def frozenOtherDiff {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (l : PaperBand1LineIdx n R0)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ' : OtherSig l.dirIdx) (j : ℕ) :
    (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
  fun ω => frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' (j + 1) ω -
    frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω

/-- Observable bad-jump event for `frozenOtherDiff`. -/
def observableOtherBad {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (l : PaperBand1LineIdx n R0)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ' : OtherSig l.dirIdx)
    (B_norm : ℝ) (j : ℕ) :
    (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop :=
  fun ω => B_norm < |frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω|

/-- Exact Doob martingale of `frozenOtherOpen`. -/
noncomputable def frozenOtherDoob {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (l : PaperBand1LineIdx n R0)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ' : OtherSig l.dirIdx)
    (k : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  ∑ j ∈ Finset.range k,
    (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω -
      μ.condExp ℱ j (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω)

/-- Truncated Doob martingale of `frozenOtherOpen`. -/
noncomputable def truncFrozenOtherDoob {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 : ℝ) (l : PaperBand1LineIdx n R0)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n)) (σ' : OtherSig l.dirIdx)
    (B_norm : ℝ) (k : ℕ) (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) : ℝ :=
  let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  ∑ j ∈ Finset.range k,
    centeredTruncation μ ℱ j
      (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
      (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω

/-- **EXACT CONDITIONAL BAD-JUMP BOUND FOR `observableOtherBad`**:
    Delegates directly to polymorphic `ConcreteBadStepTruncation.fullThreeBandKernel_oneStep_bad_of_large_coin_count`
    using `otherBand1LinesMeeting l.dirIdx A` (so every virtual line meets `A` in `≤ 1` point!). -/
theorem condExp_observableOtherBad_le {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ)
    (C0 uMax eta1 B_raw B_scale qSl_min a_virt a_thin θ_v θ_t : ℝ)
    (hBraw0 : 0 ≤ B_raw) (hBsc0 : 0 ≤ B_scale) (hqSlPos : 0 < qSl_min)
    (hθv : 0 ≤ θ_v) (hθt : 0 ≤ θ_t)
    (l : PaperBand1LineIdx n R0) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hAL : A ⊆ latticeLinePts l.dir l.toLatticeIntercept)
    (σ' : OtherSig l.dirIdx) {j : ℕ} (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hqSlGe : qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c)
    (hScaleCap :
      |1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c| *
        ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) A l.dirIdx σ').card : ℝ) ≤ B_scale)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hjLtTau : j < prefixStop (band1LineClosedRule (N := N) l) ω)
    (hGeomPre : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ∀ w ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c',
        w ∉ latticeLinePts l.dir l.toLatticeIntercept ∨ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l = 0 →
        ((((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A) ∩
          geometricBlocked (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed w).card : ℝ) +
          (Fintype.card (OtherDir l.dirIdx) : ℝ) + a_virt + a_thin ≤ B_raw) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    μ.condExp ℱ j (badIndicator (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ'
      (B_raw / qSl_min + B_scale) j)) ω ≤
      Real.exp ((Real.exp θ_v - 1) * (∑ l' ∈ otherBand1LinesMeeting l.dirIdx A, pVirtOfState spec j st l') - θ_v * a_virt) +
      Real.exp ((Real.exp θ_t - 1) * (∑ u ∈ st.openSet ∩ A, pThinOfState spec j st u) - θ_t * a_thin) := by
  intro spec μ ℱ st
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · have h0 : μ.condExp ℱ j (badIndicator (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ'
        (B_raw / qSl_min + B_scale) j)) ω = 0 := by unfold FinProbSpace.condExp; rw [ite_eq_left_iff.mpr fun h => absurd hFib h]
    rw [h0]; positivity
  let badState : FullProcessState n (PaperBand1LineIdx n R0) → Prop := fun next =>
    (next.lineState l).1 < 2 ∧
    B_raw < |((otherStateLabeledOpenSet next A l.dirIdx σ').card : ℝ) -
      ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ)|
  have hPtLe : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
      badIndicator (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' (B_raw / qSl_min + B_scale) j) ω' ≤
      if badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0 := by
    intro ω' hH hP'
    have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
      agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
    have hLt' : j < prefixStop (band1LineClosedRule (N := N) l) ω' := by
      have hIff := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le (band1LineClosedRule (N := N) l) ω' ω hH)
      omega
    unfold badIndicator
    by_cases hObs : observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' (B_raw / qSl_min + B_scale) j ω'
    · rw [ite_eq_left_iff.mpr fun h => absurd hObs h]
      have hB : badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
        unfold observableOtherBad at hObs
        have hLt1 : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' := by
          by_contra hNLt
          have hZ : frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω' = 0 := by
            unfold frozenOtherDiff; rw [frozenOtherOpen_eq_of_not_lt _ _ _ _ _ _ _ _ _ _ _ ω' j hNLt, sub_self]
          rw [hZ, abs_zero] at hObs
          have hNN : 0 ≤ B_raw / qSl_min + B_scale := by positivity
          linarith only [hObs, hNN]
        have hNextLt2 : ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 < 2 := by
          have hNotCl : ¬ band1LineClosedRule (N := N) l ⟨j + 1, Nat.succ_lt_succ hj⟩
              (pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) := fun hBad =>
            Nat.not_le_of_lt hLt1
              ((firstFailure_le_iff (fun i => band1LineClosedRule (N := N) l i (pathPrefix ω' i))
                ⟨j + 1, Nat.succ_lt_succ hj⟩).mpr ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, le_rfl, hBad⟩)
          unfold band1LineClosedRule at hNotCl
          have hPt : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) =
              ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
          rw [hPt] at hNotCl
          have hLt3 := ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).2
          have hNe : ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 ≠ 2 := fun h => hNotCl (Fin.ext h)
          omega
        refine ⟨hNextLt2, ?_⟩
        by_contra hRawLe; push Not at hRawLe
        let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
        let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
        have hq1Pos : 0 < q1 := Real.exp_pos _
        have hq0Pos : 0 < q0 := Real.exp_pos _
        have hDiffEq : frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω' =
            (1 / q1) * (((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A l.dirIdx σ').card : ℝ) -
              ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ)) +
            (1 / q1 - 1 / q0) * ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) := by
          unfold frozenOtherDiff
          rw [frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω' (j + 1) (Nat.succ_le_of_lt hj) hLt1,
              frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω' j hj.le hLt', hAtJ]
          change ((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A l.dirIdx σ').card : ℝ) / q1 -
            ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) / q0 = _
          field_simp [hq1Pos.ne', hq0Pos.ne']; ring
        have hAbsLe : |frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω'| ≤
            B_raw / qSl_min + B_scale := by
          rw [hDiffEq]
          refine le_trans (abs_add_le _ _) ?_
          have hAbsCard : |((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ)| =
              ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hq1Pos), hAbsCard]
          have hT1 : (1 / q1) * |((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A l.dirIdx σ').card : ℝ) -
              ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ)| ≤ B_raw / qSl_min := by
            calc _ ≤ (1 / q1) * B_raw := mul_le_mul_of_nonneg_left hRawLe (by positivity)
              _ = B_raw / q1 := by ring
              _ ≤ B_raw / qSl_min := div_le_div_of_nonneg_left hBraw0 hqSlPos hqSlGe
          have hSc' : |1 / q1 - 1 / q0| * ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) ≤ B_scale := hScaleCap
          linarith only [hT1, hSc']
        linarith only [hObs, hAbsLe]
      rw [ite_eq_left_iff.mpr fun h => absurd hB h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hObs]; split_ifs <;> norm_num
  have hStep1 : μ.condExp ℱ j (badIndicator (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ'
        (B_raw / qSl_min + B_scale) j)) ω ≤
      μ.condExp ℱ j (fun ω' => if badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then (1 : ℝ) else 0) ω := by
    unfold FinProbSpace.condExp
    rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
    apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
    refine Finset.sum_le_sum fun ω' _ => ?_
    split_ifs with hH
    · by_cases hP' : 0 < μ.prob ω'
      · exact mul_le_mul_of_nonneg_left (hPtLe ω' hH hP') hP'.le
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω'); simp [h0]
    · exact le_rfl
  refine le_trans hStep1 ?_
  have hStLt2 : (st.lineState l).1 < 2 := by
    have hNotCl : ¬ band1LineClosedRule (N := N) l ⟨j, Nat.lt_succ_of_le hj.le⟩
        (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) := fun hBad =>
      Nat.not_le_of_lt hjLtTau
        ((firstFailure_le_iff (fun i => band1LineClosedRule (N := N) l i (pathPrefix ω i))
          ⟨j, Nat.lt_succ_of_le hj.le⟩).mpr ⟨⟨j, Nat.lt_succ_of_le hj.le⟩, le_rfl, hBad⟩)
    unfold band1LineClosedRule at hNotCl
    have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
    rw [hPt] at hNotCl
    have hLt3 := (st.lineState l).2
    have hNe : (st.lineState l).1 ≠ 2 := fun h => hNotCl (Fin.ext h)
    omega
  have hRes := fullThreeBandKernel_oneStep_bad_of_large_coin_count spec hj ω hFib hNotAb hNonempty
    badState (otherBand1LinesMeeting l.dirIdx A) (st.openSet ∩ A) hθv hθt a_virt a_thin (fun c' hc' w hw vc tc hB => by
      have hNoClose : w ∉ latticeLinePts l.dir l.toLatticeIntercept ∨ st.lineState l = 0 := by
        by_contra hNot; push Not at hNot
        have hSt1 : st.lineState l = 1 := Fin.ext (by
          have hNe0 : (st.lineState l).1 ≠ 0 := fun h => hNot.2 (Fin.ext h); omega)
        have hNext2 : (stepFromCoins spec.linePts st w vc tc).lineState l = 2 := by
          unfold stepFromCoins; dsimp only
          have hwL : w ∈ spec.linePts l := hNot.1
          rw [ite_eq_right_iff.mpr (fun h => (h.2.1 hwL).elim), ite_eq_left_iff.mpr (fun h => absurd hwL h), hSt1]; rfl
        have hLt2 := hB.1; rw [hNext2] at hLt2; exact lt_irrefl 2 hLt2
      have hG := hGeomPre c' hc' w hw hNoClose
      have h4 : |((otherStateLabeledOpenSet (stepFromCoins spec.linePts st w vc tc) A l.dirIdx σ').card : ℝ) -
            ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ)| ≤
          (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) +
          (Fintype.card (OtherDir l.dirIdx) : ℝ) +
          bernHitCount (otherBand1LinesMeeting l.dirIdx A) vc +
          bernHitCount (st.openSet ∩ A) tc :=
        stepFromCoins_otherStateLabeledOpenSet_card_diff_le st l A hAL w vc tc σ' hB.1
      by_contra hNeither; push Not at hNeither
      linarith only [h4, hG, hB.2, hNeither.1, hNeither.2])
  refine le_trans (le_of_eq ?_) hRes
  congr 1; funext ω'
  by_cases h : badState (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) <;> simp [h]

set_option maxHeartbeats 400000 in
/-- **EXACT ALGEBRAIC CANCELLATION FOR `(D - 1)`-DIRECTION FROZEN ONE-STEP CONDITIONAL DRIFT**:
    On `{j < τ_l}` (`st.lineState l < 2`), reduces the conditional drift residual of `frozenOtherOpen`
    DIRECTLY to `ConcreteGloExtClosure.concretePaperSpecFull_oneStep_normDrift_err_le_signed`!
    - Case `st.lineState l = 0`: `next.lineState l < 2` almost surely, and summing `extSig false` +
      `extSig true` cancels `-rC d₀ * X_j + rC d₀ * X_j = 0` identically!
    - Case `st.lineState l = 1`: freezing at `next.lineState l = 2` adds `+rC d₀ * X_j` (via
      `fullThreeBandKernel_oneStep_lineBump_eq_target`), cancelling `-rC d₀ * X_j` identically! -/
theorem frozenOtherOpen_oneStep_drift_le
    {n N j : ℕ} (hn3 : 3 ≤ n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ) (hj : j < N)
    (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (l : PaperBand1LineIdx n R0) (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hAL : A ⊆ latticeLinePts l.dir l.toLatticeIntercept)
    (hASub : A ⊆ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c)
    (hANonempty : A.Nonempty)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (hPos : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
      (initFullState n (PaperBand1LineIdx n R0)) N).prob ω)
    (hjLtTau : j < prefixStop (band1LineClosedRule (N := N) l) ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      u ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u) +
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pSub j u ≤ 1)
    (hSlackAll : ∀ l' : PaperBand1LineIdx n R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l').1 < 2 →
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).linePts l') ≤
        (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l' ∧
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l' ≤ 1 ∧
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).linePts l') < 1)
    {c_cap L_rate p_site R1 H_low B3_rate P_sub Δ_max : ℝ}
    (hcPos : 0 < c_cap) (hLPos : 0 < L_rate)
    (hp0 : 0 ≤ p_site) (hR10 : 0 ≤ R1) (hLow0 : 0 ≤ H_low) (hB30 : 0 ≤ B3_rate) (hPSub0 : 0 ≤ P_sub)
    (hDeltaLe1 : Δ_max ≤ 1)
    (hCapNext : ∀ d' : PaperBand1DirIdx R0, band1CumLoadStep M_dir n (j + 1) d'.1 (c.band1Band d') ≤ 2 - c_cap)
    (hRateLeL : ∀ d' : PaperBand1DirIdx R0, band1TildeLambda M_dir (certStageOfStep n j) d'.1 (c.band1Band d') ≤ L_rate)
    (hSiteHit : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      realHitProb ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).cellPts c') {u} ≤ p_site)
    (hRateAll : ∀ l' : PaperBand1LineIdx n R0,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).targetRate j l' ≤ R1)
    (hHLowLe : (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).hLowMax j ≤ H_low)
    (hB3All : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      band3DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u ≤ B3_rate)
    (hPSubAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).pSub j u ≤ P_sub)
    (hΔLe :
      (concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
       concreteAlphaTotGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass
          (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c) * Real.log (n : ℝ) ≤ Δ_max)
    {E_b3_sum : ℝ}
    (hB3Sum : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      |band3DelProb (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 j u *
          (Real.log (n : ℝ) / (n : ℝ))| ≤ E_b3_sum) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let D : ℝ := (Fintype.card (PaperBand1DirIdx R0) : ℝ)
    let twoPowD : ℝ := (Fintype.card (Band1StateSig R0) : ℝ)
    let twoPowDm1 : ℝ := (Fintype.card (OtherSig l.dirIdx) : ℝ)
    let qSl_cur := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
    let qSl_next := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
    let rCO : OtherDir l.dirIdx → ℝ := fun d' => band1BlockTargetRate M_dir n j d'.1.1 (c.band1Band d'.1)
    let e := fun m τ' =>
      frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω -
        ((A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n m c τ')
    let M_m := fun m τ' => frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω
    let e1 : ℝ := 4 * (L_rate / (n : ℝ)) ^ 2 / c_cap
    let stepB : ℝ := 2 * L_rate / (c_cap * (n : ℝ)) + e1
    (∑ σ' : OtherSig l.dirIdx,
      |((e (j + 1) σ' - M_m (j + 1) σ') - (e j σ' - M_m j σ')) -
        (metzlerOp rCO (e j) σ' - e j σ')|) ≤
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
          Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
      twoPowDm1 * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) +
      2 * twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
  intro hn spec st D twoPowD twoPowDm1 qSl_cur qSl_next rCO e M_m e1 stepB
  let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hGe : μ.prob ω ≤ μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      exact Finset.single_le_sum (f := fun ω' => if ℱ.hist j ω' = ℱ.hist j ω then μ.prob ω' else 0)
        (fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl) (Finset.mem_univ ω) |>
        fun h => by simpa only [↓reduceIte] using h
    linarith only [hPos, hGe]
  let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
  let X := fun m σ => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ m ω
  let Y := fun m σ' => frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' m ω
  let βO := fun m σ' => (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n m c σ'
  -- Exact raw drift bound on `X` from `ConcreteGloExtClosure.concretePaperSpecFull_oneStep_normDrift_err_le_band3Disc`!
  have hSigned0 := concretePaperSpecFull_oneStep_normDrift_err_le_band3Disc hn3 R0 M_dir RB2 C0 uMax eta1 hj
    hC0 huMax heta1 c A hASub ω hPos hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
    hcPos hLPos hp0 hR10 hLow0 hB30 hPSub0 hDeltaLe1 hCapNext hRateLeL
    hSiteHit hRateAll hHLowLe hB3All hPSubAll hΔLe
  have hSigned :
      (∑ σ : Band1StateSig R0,
        let eX : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω -
          ((A.card : ℝ) * band1SigProbStep M_dir n m c τ)
        let MX : ℕ → Band1StateSig R0 → ℝ := fun m τ =>
          normStateDoobMartingale (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A τ m ω
        |((eX (j + 1) σ - MX (j + 1) σ) - (eX j σ - MX j σ)) - (metzlerOp rC (eX j) σ - eX j σ)|) ≤
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
          Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
      twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
    have hQNextPos : 0 < qSl_next := Real.exp_pos _
    have hSumB3 : (∑ v ∈ st.openSet ∩ A,
          |band3DelProb spec j st v -
            concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))|) ≤
        ((st.openSet ∩ A).card : ℝ) * E_b3_sum := by
      calc _ ≤ ∑ _v ∈ st.openSet ∩ A, E_b3_sum := Finset.sum_le_sum fun v hv => hB3Sum v hv
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (1 / qSl_next) *
        ((∑ v ∈ st.openSet ∩ A,
            |band3DelProb spec j st v -
              concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 j v * (Real.log (n : ℝ) / (n : ℝ))|) +
         ((st.openSet ∩ A).card : ℝ) * detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD) ≤
        (((st.openSet ∩ A).card : ℝ) / qSl_next) *
          (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD) := by
      have hMul := mul_le_mul_of_nonneg_left
        (add_le_add hSumB3 (le_refl (((st.openSet ∩ A).card : ℝ) * detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD)))
        (by positivity : (0 : ℝ) ≤ 1 / qSl_next)
      have hEq : (1 / qSl_next) * (((st.openSet ∩ A).card : ℝ) * E_b3_sum +
            ((st.openSet ∩ A).card : ℝ) * detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD) =
          (((st.openSet ∩ A).card : ℝ) / qSl_next) *
            (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD) := by ring
      rw [hEq] at hMul; exact hMul
    have hSplit : (((st.openSet ∩ A).card : ℝ) / qSl_next) *
          (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
            Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) =
        (((st.openSet ∩ A).card : ℝ) / qSl_next) *
          (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD) +
        (((st.openSet ∩ A).card : ℝ) / qSl_next) *
          (Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) := by ring
    dsimp only at hSigned0
    linarith only [hSigned0, h1, hSplit]
  -- Define `rawErr σ := 𝔼[X_{j+1} σ - X_j σ | ℱ_j] ω - (metzlerOp rC (X j) σ - X j σ)`!
  let rawErr : Band1StateSig R0 → ℝ := fun σ =>
    μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
      normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
    (metzlerOp rC (X j) σ - X j σ)
  -- Link `rawErr` to `hSigned` (`e_X` + `band1SigProbStep_euler_err`)!
  have hRawErrSum : (∑ σ : Band1StateSig R0, |rawErr σ|) ≤
      (((st.openSet ∩ A).card : ℝ) / qSl_next) *
        (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
          Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
      (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
      2 * twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
    let βX := fun m σ => (A.card : ℝ) * band1SigProbStep M_dir n m c σ
    have hMetScale : ∀ (κ : ℝ) (f : Band1StateSig R0 → ℝ) (σ : Band1StateSig R0),
        metzlerOp rC (fun τ => κ * f τ) σ = κ * metzlerOp rC f σ := fun κ f σ => by
      unfold metzlerOp
      have hS : (∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * (κ * f (Function.update σ d false)) else 0) =
          κ * ∑ d : PaperBand1DirIdx R0, if σ d = true then rC d * f (Function.update σ d false) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      rw [hS]; ring
    have hPerSig : ∀ σ : Band1StateSig R0,
        |rawErr σ| ≤
          |μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
              normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
            (βX (j + 1) σ - βX j σ) -
            (metzlerOp rC (fun τ => X j τ - βX j τ) σ - (X j σ - βX j σ))| +
          (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := fun σ => by
      have hId : rawErr σ =
          (μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
              normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
            (βX (j + 1) σ - βX j σ) -
            (metzlerOp rC (fun τ => X j τ - βX j τ) σ - (X j σ - βX j σ))) +
          (βX (j + 1) σ - metzlerOp rC (βX j) σ) := by
        have hSub : metzlerOp rC (fun τ => X j τ - βX j τ) σ = metzlerOp rC (X j) σ - metzlerOp rC (βX j) σ := by
          have h1 : (fun τ => X j τ - βX j τ) = fun τ => X j τ + (-1 : ℝ) * βX j τ := funext fun τ => by ring
          rw [h1, metzlerOp_add, hMetScale]; ring
        dsimp only [rawErr]; rw [hSub]; ring
      have hEul : |βX (j + 1) σ - metzlerOp rC (βX j) σ| ≤ (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
        have hM : metzlerOp rC (βX j) σ = (A.card : ℝ) * metzlerOp rC (band1SigProbStep M_dir n j c) σ :=
          hMetScale (A.card : ℝ) (band1SigProbStep M_dir n j c) σ
        rw [hM, show βX (j + 1) σ - (A.card : ℝ) * metzlerOp rC (band1SigProbStep M_dir n j c) σ =
            (A.card : ℝ) * (band1SigProbStep M_dir n (j + 1) c σ - metzlerOp rC (band1SigProbStep M_dir n j c) σ) by
          dsimp only [βX]; ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (band1SigProbStep_euler_err hn c σ hcPos hLPos hCapNext hRateLeL) (Nat.cast_nonneg _)
      rw [hId]; exact le_trans (abs_add_le _ _) (add_le_add le_rfl hEul)
    have hSignedMatch : (∑ σ : Band1StateSig R0,
          |μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
              normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
            (βX (j + 1) σ - βX j σ) -
            (metzlerOp rC (fun τ => X j τ - βX j τ) σ - (X j σ - βX j σ))|) ≤
        (((st.openSet ∩ A).card : ℝ) / qSl_next) *
          (E_b3_sum + detSiteDriftErrBudget D p_site R1 H_low B3_rate P_sub twoPowD +
            Δ_max ^ 2 + (certAlphaDiscStepLip / 2) * (Real.log (n : ℝ) / ((n : ℝ) ^ 2))) +
        (4 * Δ_max * (D * R1)) * (((st.openSet ∩ A).card : ℝ) / qSl_cur) +
        twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => congrArg abs ?_)) hSigned
      dsimp only [X, βX, normStateDoobMartingale]
      rw [Finset.sum_range_succ]; ring
    have hSumSplit : (∑ σ : Band1StateSig R0,
          (|μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
              normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
            (βX (j + 1) σ - βX j σ) -
            (metzlerOp rC (fun τ => X j τ - βX j τ) σ - (X j σ - βX j σ))| +
          (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2))) =
        (∑ σ : Band1StateSig R0,
          |μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
              normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
            (βX (j + 1) σ - βX j σ) -
            (metzlerOp rC (fun τ => X j τ - βX j τ) σ - (X j σ - βX j σ))|) +
        twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [twoPowD]; ring
    calc ∑ σ : Band1StateSig R0, |rawErr σ|
        ≤ ∑ σ : Band1StateSig R0,
            (|μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ (j + 1) ω' -
                normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A σ j ω') ω -
              (βX (j + 1) σ - βX j σ) -
              (metzlerOp rC (fun τ => X j τ - βX j τ) σ - (X j σ - βX j σ))| +
            (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) := Finset.sum_le_sum fun σ _ => hPerSig σ
      _ = _ := hSumSplit
      _ ≤ _ := by
          have hMul2 : 2 * twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) =
              twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) +
              twoPowD * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by ring
          linarith only [hSignedMatch, hMul2]
  -- Now prove the EXACT algebraic identity relating `frozenOtherOpen`'s drift to `rawErr`!
  have hStLt2 : (st.lineState l).1 < 2 := by
    have hNotCl : ¬ band1LineClosedRule (N := N) l ⟨j, Nat.lt_succ_of_le hj.le⟩
        (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) := fun hBad =>
      Nat.not_le_of_lt hjLtTau
        ((firstFailure_le_iff (fun i => band1LineClosedRule (N := N) l i (pathPrefix ω i))
          ⟨j, Nat.lt_succ_of_le hj.le⟩).mpr ⟨⟨j, Nat.lt_succ_of_le hj.le⟩, le_rfl, hBad⟩)
    unfold band1LineClosedRule at hNotCl
    have hPt : pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩ (Fin.last j) = st := by unfold pathPrefix; congr 1
    rw [hPt] at hNotCl
    have hLt3 := (st.lineState l).2
    have hNe : (st.lineState l).1 ≠ 2 := fun h => hNotCl (Fin.ext h)
    omega
  have hTargetL : spec.targetRate j l = rC l.dirIdx := by
    rcases hANonempty with ⟨u₀, hu₀⟩
    have hlEq : l = band1LineOfPtDir l.dirIdx u₀ := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l u₀).mp (hAL hu₀)
    rw [hlEq]
    exact concretePaperSpecFull_targetRate_on_cell hn R0 M_dir RB2 C0 uMax eta1 j c (hASub hu₀) l.dirIdx
  -- Exact identity for the `(D - 1)`-direction Metzler drift!
  have hOtherRaw : ∀ σ' : OtherSig l.dirIdx,
      μ.condExp ℱ j (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω -
        (metzlerOp rCO (Y j) σ' - Y j σ') =
      if st.lineState l = 0 then rawErr (extSig l.dirIdx false σ') + rawErr (extSig l.dirIdx true σ')
      else rawErr (extSig l.dirIdx true σ') := by
    intro σ'
    have hY_eq_X : ∀ τ' : OtherSig l.dirIdx,
        Y j τ' = X j (extSig l.dirIdx (decide (st.lineState l = 1)) τ') := fun τ' => by
      dsimp only [Y, X]
      rw [frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω j hj.le hjLtTau]
      unfold normStateOpenCount; simp only [hj.le, ↓reduceDIte]
      rw [otherStateLabeledOpenSet_eq_stateLabeled st l A hAL τ']
    have hX_zero : ∀ {b : Bool}, b ≠ decide (st.lineState l = 1) → ∀ τ' : OtherSig l.dirIdx,
        X j (extSig l.dirIdx b τ') = 0 := fun hb τ' => by
      dsimp only [X]; unfold normStateOpenCount; simp only [hj.le, ↓reduceDIte]
      rw [stateLabeledOpenSet_extSig_empty_of_ne st l A hAL hb τ', Finset.card_empty, Nat.cast_zero, zero_div]
    -- Split `st.lineState l = 0` vs `st.lineState l = 1`!
    by_cases hSt0 : st.lineState l = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hSt0 h]
      have hDecF : decide (st.lineState l = 1) = false := decide_eq_false (by rw [hSt0]; decide)
      -- On the `ℱ_j`-fiber, `next.lineState l < 2` almost surely (since `st.lineState l = 0`), so
      -- `frozenOtherDiff σ' = ΔX (extSig false σ') + ΔX (extSig true σ')` pointwise!
      have hPtEq : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
          frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω' =
          (normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx false σ') (j + 1) ω' -
           normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx false σ') j ω') +
          (normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') (j + 1) ω' -
           normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') j ω') := by
        intro ω' hH hP'
        have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
          agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        have hLt' : j < prefixStop (band1LineClosedRule (N := N) l) ω' := by
          have hIff := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le (band1LineClosedRule (N := N) l) ω' ω hH)
          omega
        -- From `fullThreeBandKernel` step starting at `st.lineState l = 0`, `next.lineState l` is `0` or `1` (`< 2`)!
        have hNextLt2 : ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 < 2 := by
          have hStep := (markovPathSpace_step_lineState spec ω' hP' ⟨j, hj⟩ l).2
          have hCast : (⟨j, hj⟩ : Fin N).castSucc = ⟨j, Nat.lt_succ_of_le hj.le⟩ := Fin.ext rfl
          have hSucc : (⟨j, hj⟩ : Fin N).succ = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext rfl
          rw [hCast, hSucc, hAtJ, hSt0] at hStep
          exact Nat.lt_of_le_of_lt hStep (by decide)
        have hLt1' : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' := by
          by_contra hNot; push Not at hNot
          have hEq : prefixStop (band1LineClosedRule (N := N) l) ω' = j + 1 := by omega
          have hF := ((firstFailure_eq_iff (fun i => band1LineClosedRule (N := N) l i (pathPrefix ω' i))
            ⟨j + 1, Nat.succ_lt_succ hj⟩).mp hEq).1
          unfold band1LineClosedRule at hF
          have hPt : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) =
              ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
          have hF' : (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l = 2 := by
            simpa only [hPt] using hF
          rw [hF'] at hNextLt2; exact lt_irrefl 2 hNextLt2
        unfold frozenOtherDiff
        rw [frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω' (j + 1) (Nat.succ_le_of_lt hj) hLt1',
            frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω' j hj.le hLt', hAtJ]
        unfold normStateOpenCount
        simp only [Nat.succ_le_of_lt hj, hj.le, ↓reduceDIte, hAtJ]
        rw [otherStateLabeledOpenSet_eq_stateLabeled st l A hAL σ', hDecF]
        rw [stateLabeledOpenSet_extSig_empty_of_ne (b := true) st l A hAL (by rw [hDecF]; decide) σ',
            Finset.card_empty, Nat.cast_zero, zero_div, sub_zero]
        -- At `j + 1`, split `decide ((ω' (j+1)).lineState l = 1)` into `false` vs `true`!
        let next := ω' ⟨j + 1, Nat.succ_lt_succ hj⟩
        rw [otherStateLabeledOpenSet_eq_stateLabeled next l A hAL σ']
        cases hb1 : decide (next.lineState l = 1)
        · rw [stateLabeledOpenSet_extSig_empty_of_ne (b := true) next l A hAL (by rw [hb1]; decide) σ',
              Finset.card_empty, Nat.cast_zero, zero_div]; ring
        · rw [stateLabeledOpenSet_extSig_empty_of_ne (b := false) next l A hAL (by rw [hb1]; decide) σ',
              Finset.card_empty, Nat.cast_zero, zero_div]; ring
      have hCEEq : μ.condExp ℱ j (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω =
          μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx false σ') (j + 1) ω' -
            normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx false σ') j ω') ω +
          μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') (j + 1) ω' -
            normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') j ω') ω := by
        rw [← μ.condExp_add ℱ j]
        unfold FinProbSpace.condExp
        rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
        congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
        split_ifs with hH
        · by_cases hP' : 0 < μ.prob ω'
          · rw [hPtEq ω' hH hP']
          · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω'); simp [h0]
        · rfl
      -- Exact Metzler cancellation on `st.lineState l = 0`:
      -- `(metzlerOp rC X (extSig false σ') - X (extSig false σ')) + (metzlerOp rC X (extSig true σ') - X (extSig true σ'))`
      -- `= metzlerOp rCO Y σ' - Y σ'`!
      have hMetCancel :
          (metzlerOp rC (X j) (extSig l.dirIdx false σ') - X j (extSig l.dirIdx false σ')) +
          (metzlerOp rC (X j) (extSig l.dirIdx true σ') - X j (extSig l.dirIdx true σ')) =
          metzlerOp rCO (Y j) σ' - Y j σ' :=
        metzlerOp_extSig_cancel_false l.dirIdx rC (X j) (Y j) (extSig l.dirIdx)
          (extSig_d0 l.dirIdx) (extSig_other l.dirIdx)
          (hX_zero (by rw [hDecF]; decide)) (fun τ' => by rw [hY_eq_X τ', hDecF]) σ'
      rw [hCEEq]; dsimp only [rawErr]; linarith only [hMetCancel]
    · -- Case 2: `st.lineState l = 1`!
      rw [ite_eq_right_iff.mpr fun h => absurd h hSt0]
      have hSt1 : st.lineState l = 1 := Fin.ext (by
        have hNe0 : (st.lineState l).1 ≠ 0 := fun h => hSt0 (Fin.ext h); omega)
      have hDecT : decide (st.lineState l = 1) = true := decide_eq_true hSt1
      -- Pointwise on the fiber: `frozenOtherDiff σ' = ΔX (extSig true σ') + (if next.lineState l = 2 then Y j σ' else 0)`!
      have hPtEq : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
          frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω' =
          (normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') (j + 1) ω' -
           normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') j ω') +
          (if (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l = bumpLineState (st.lineState l) then Y j σ' else 0) := by
        intro ω' hH hP'
        have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
          agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        have hLt' : j < prefixStop (band1LineClosedRule (N := N) l) ω' := by
          have hIff := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le (band1LineClosedRule (N := N) l) ω' ω hH)
          omega
        have hBump2 : bumpLineState (st.lineState l) = 2 := by rw [hSt1]; rfl
        rw [hBump2]
        have hInvNext := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω' hP' (j + 1) (Nat.succ_le_of_lt hj)
        have hMono : 1 ≤ ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 := by
          have hStep := (markovPathSpace_step_lineState spec ω' hP' ⟨j, hj⟩ l).1
          have hCast : (⟨j, hj⟩ : Fin N).castSucc = ⟨j, Nat.lt_succ_of_le hj.le⟩ := Fin.ext rfl
          have hSucc : (⟨j, hj⟩ : Fin N).succ = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext rfl
          rw [hCast, hSucc, hAtJ, hSt1] at hStep; exact hStep
        by_cases hCl2 : (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l = 2
        · have hNotLt1 : ¬ (j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω') := by
            push Not
            exact (firstFailure_le_iff (fun i => band1LineClosedRule (N := N) l i (pathPrefix ω' i))
              ⟨j + 1, Nat.succ_lt_succ hj⟩).mpr ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, le_rfl, by
                unfold band1LineClosedRule
                have hPt : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) =
                    ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
                rw [hPt]; exact hCl2⟩
          unfold frozenOtherDiff
          rw [frozenOtherOpen_eq_of_not_lt _ _ _ _ _ _ _ _ _ _ _ ω' j hNotLt1, sub_self,
              ite_eq_left_iff.mpr fun h => absurd hCl2 h]
          have hEmptyNext : stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A (extSig l.dirIdx true σ') = ∅ := by
            ext u; simp only [stateLabeledOpenSet, Finset.mem_filter, Finset.mem_inter, Finset.notMem_empty, iff_false]
            rintro ⟨⟨hO, hA⟩, _⟩
            exact Finset.disjoint_left.mp (hInvNext.1 l hCl2) hO (hAL hA)
          have hXNext0 : normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') (j + 1) ω' = 0 := by
            unfold normStateOpenCount; simp only [Nat.succ_le_of_lt hj, ↓reduceDIte, hEmptyNext, Finset.card_empty, Nat.cast_zero, zero_div]
          have hXJ : normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') j ω' = Y j σ' := by
            rw [hY_eq_X σ', hDecT]; dsimp only [X]; unfold normStateOpenCount
            simp only [hj.le, ↓reduceDIte, hAtJ]; rfl
          rw [hXNext0, hXJ]; ring
        · have hNext1 : (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l = 1 := Fin.ext (by
            have hLt3 := ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).2
            have hNe2 : ((ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l).1 ≠ 2 := fun h => hCl2 (Fin.ext h)
            omega)
          have hLt1' : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' := by
            by_contra hNot; push Not at hNot
            have hEq : prefixStop (band1LineClosedRule (N := N) l) ω' = j + 1 := by omega
            have hF := ((firstFailure_eq_iff (fun i => band1LineClosedRule (N := N) l i (pathPrefix ω' i))
              ⟨j + 1, Nat.succ_lt_succ hj⟩).mp hEq).1
            unfold band1LineClosedRule at hF
            have hPt : pathPrefix ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ (Fin.last (j + 1)) =
                ω' ⟨j + 1, Nat.succ_lt_succ hj⟩ := by unfold pathPrefix; congr 1
            have hF' : (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l = 2 := by simpa only [hPt] using hF
            exact hCl2 hF'
          unfold frozenOtherDiff
          rw [frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω' (j + 1) (Nat.succ_le_of_lt hj) hLt1',
              frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω' j hj.le hLt',
              ite_eq_right_iff.mpr fun h => absurd h hCl2, add_zero]
          unfold normStateOpenCount
          simp only [Nat.succ_le_of_lt hj, hj.le, ↓reduceDIte, hAtJ]
          rw [otherStateLabeledOpenSet_eq_stateLabeled _ l A hAL σ', hNext1, decide_eq_true rfl,
              otherStateLabeledOpenSet_eq_stateLabeled st l A hAL σ', hDecT]
      have hBumpProb : μ.condExp ℱ j (fun ω' =>
            if (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l = bumpLineState (st.lineState l) then Y j σ' else 0) ω =
          rC l.dirIdx * Y j σ' := by
        have hEqFn : (fun ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0) =>
              if (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l = bumpLineState (st.lineState l) then Y j σ' else 0) =
            fun ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0) =>
              Y j σ' * (if (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l = bumpLineState (st.lineState l) then (1 : ℝ) else 0) :=
          funext fun ω' => by split_ifs <;> ring
        rw [hEqFn, μ.condExp_const_mul ℱ j]
        have hSl := hSlackAll l hStLt2
        have hLine := fullThreeBandKernel_oneStep_lineBump_eq_target spec hj l ω hFib hNotAb hNonempty hStLt2
          hSl.1 hSl.2.1 hSl.2.2
        rw [hLine, hTargetL]; ring
      have hCEEq : μ.condExp ℱ j (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω =
          μ.condExp ℱ j (fun ω' => normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') (j + 1) ω' -
            normStateOpenCount (N := N) hn R0 M_dir RB2 C0 uMax eta1 c A (extSig l.dirIdx true σ') j ω') ω +
          rC l.dirIdx * Y j σ' := by
        rw [← hBumpProb, ← μ.condExp_add ℱ j]
        unfold FinProbSpace.condExp
        rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
        congr 1; refine Finset.sum_congr rfl fun ω' _ => ?_
        split_ifs with hH
        · by_cases hP' : 0 < μ.prob ω'
          · rw [hPtEq ω' hH hP']
          · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω'); simp [h0]
        · rfl
      -- Exact Metzler cancellation on `st.lineState l = 1`:
      -- `metzlerOp rC X (extSig true σ') - X (extSig true σ') + rC d₀ * Y σ' = metzlerOp rCO Y σ' - Y σ'`!
      have hMetCancel :
          (metzlerOp rC (X j) (extSig l.dirIdx true σ') - X j (extSig l.dirIdx true σ')) + rC l.dirIdx * Y j σ' =
          metzlerOp rCO (Y j) σ' - Y j σ' :=
        metzlerOp_extSig_cancel_true l.dirIdx rC (X j) (Y j) (extSig l.dirIdx)
          (extSig_d0 l.dirIdx) (extSig_other l.dirIdx)
          (hX_zero (by rw [hDecT]; decide)) (fun τ' => by rw [hY_eq_X τ', hDecT]) σ'
      rw [hCEEq]; dsimp only [rawErr]; linarith only [hMetCancel]
  -- Combine `hOtherRaw`, `otherBand1SigProbStep_euler_err`, and `hRawErrSum`!
  have hEachTerm : ∀ σ' : OtherSig l.dirIdx,
      |((e (j + 1) σ' - M_m (j + 1) σ') - (e j σ' - M_m j σ')) -
        (metzlerOp rCO (e j) σ' - e j σ')| ≤
      (|rawErr (extSig l.dirIdx false σ')| + |rawErr (extSig l.dirIdx true σ')|) +
      (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := fun σ' => by
    have hDoobId : ((e (j + 1) σ' - M_m (j + 1) σ') - (e j σ' - M_m j σ')) -
        (metzlerOp rCO (e j) σ' - e j σ') =
        (μ.condExp ℱ j (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω -
          (metzlerOp rCO (Y j) σ' - Y j σ')) -
        (βO (j + 1) σ' - metzlerOp rCO (βO j) σ') := by
      have hMSub : M_m (j + 1) σ' - M_m j σ' =
          frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω -
          μ.condExp ℱ j (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω := by
        dsimp only [M_m]; unfold frozenOtherDoob; rw [Finset.sum_range_succ]; ring
      have hMetSub : metzlerOp rCO (e j) σ' = metzlerOp rCO (Y j) σ' - metzlerOp rCO (βO j) σ' := by
        have h1 : e j = fun τ' => Y j τ' + (-1 : ℝ) * βO j τ' := funext fun τ' => by dsimp only [e, Y, βO]; ring
        rw [h1, metzlerOp_add, metzlerOp_const_mul]; ring
      rw [hMetSub]; dsimp only [e, Y, βO, frozenOtherDiff] at hMSub ⊢; linarith only [hMSub]
    rw [hDoobId, hOtherRaw σ']
    have hEulO : |βO (j + 1) σ' - metzlerOp rCO (βO j) σ'| ≤ (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
      have hM : metzlerOp rCO (βO j) σ' = (A.card : ℝ) * metzlerOp rCO (otherBand1SigProbStep l.dirIdx M_dir n j c) σ' :=
        metzlerOp_const_mul rCO (A.card : ℝ) (otherBand1SigProbStep l.dirIdx M_dir n j c) σ'
      rw [hM, show βO (j + 1) σ' - (A.card : ℝ) * metzlerOp rCO (otherBand1SigProbStep l.dirIdx M_dir n j c) σ' =
          (A.card : ℝ) * (otherBand1SigProbStep l.dirIdx M_dir n (j + 1) c σ' -
            metzlerOp rCO (otherBand1SigProbStep l.dirIdx M_dir n j c) σ') by dsimp only [βO]; ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hDm1LeD : (Fintype.card (OtherDir l.dirIdx) : ℝ) ≤ D := by
        dsimp only [D]; exact_mod_cast Fintype.card_subtype_le _
      have hEulBase := otherBand1SigProbStep_euler_err hn l.dirIdx c σ' hcPos hLPos hCapNext hRateLeL
      have hMonoD : (Fintype.card (OtherDir l.dirIdx) : ℝ) * e1 +
          ((Fintype.card (OtherDir l.dirIdx) : ℝ) * stepB) ^ 2 ≤ D * e1 + (D * stepB) ^ 2 := by
        have he10 : 0 ≤ e1 := by dsimp only [e1]; positivity
        have hst0 : 0 ≤ stepB := by dsimp only [stepB, e1]; positivity
        have h1 : (Fintype.card (OtherDir l.dirIdx) : ℝ) * e1 ≤ D * e1 := mul_le_mul_of_nonneg_right hDm1LeD he10
        have h2 : ((Fintype.card (OtherDir l.dirIdx) : ℝ) * stepB) ^ 2 ≤ (D * stepB) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hDm1LeD hst0) 2
        linarith only [h1, h2]
      exact mul_le_mul_of_nonneg_left (le_trans hEulBase hMonoD) (Nat.cast_nonneg _)
    have hRaw1 : |(if st.lineState l = 0 then rawErr (extSig l.dirIdx false σ') + rawErr (extSig l.dirIdx true σ')
          else rawErr (extSig l.dirIdx true σ'))| ≤
        |rawErr (extSig l.dirIdx false σ')| + |rawErr (extSig l.dirIdx true σ')| := by
      split_ifs
      · exact abs_add_le _ _
      · linarith only [abs_nonneg (rawErr (extSig l.dirIdx false σ'))]
    exact le_trans (abs_sub _ _) (add_le_add hRaw1 hEulO)
  have hSumBij : (∑ σ' : OtherSig l.dirIdx, (|rawErr (extSig l.dirIdx false σ')| + |rawErr (extSig l.dirIdx true σ')|)) =
      ∑ σ : Band1StateSig R0, |rawErr σ| :=
    sum_extSig_eq_sum l.dirIdx (extSig l.dirIdx) (extSig_d0 l.dirIdx) (extSig_other l.dirIdx) (fun σ => |rawErr σ|)
  calc _ ≤ ∑ σ' : OtherSig l.dirIdx,
        ((|rawErr (extSig l.dirIdx false σ')| + |rawErr (extSig l.dirIdx true σ')|) +
          (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2)) := Finset.sum_le_sum fun σ' _ => hEachTerm σ'
    _ = (∑ σ : Band1StateSig R0, |rawErr σ|) + twoPowDm1 * (A.card : ℝ) * (D * e1 + (D * stepB) ^ 2) := by
        rw [Finset.sum_add_distrib, hSumBij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := by linarith only [hRawErrSum]

/-! ### 5. Substantial Band-1 Line-Cell Single Tail & Complete `ruleGloBand1LineOpenTrack` First-Failure Tail -/

/-- Exact one-step absolute increment expectation bound for `otherStateLabeledOpenSet` on `{j < τ_l}`:
    reduces directly to `fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le` via
    `extSig false` + `extSig true` (when `st.lineState l = 0`) or `extSig true` + `rC d₀ * |otherSet|`
    (when `st.lineState l = 1`)! -/
theorem fullThreeBandKernel_oneStep_abs_otherOpenDiff_expect_le
    {n N : ℕ} (hn : 0 < n) (R0 M_dir RB2 : ℕ) (C0 uMax eta1 : ℝ)
    {j : ℕ} (hj : j < N) (l : PaperBand1LineIdx n R0)
    (c : PaperRefinedCell R0) (A : Finset (Fin n × Fin n))
    (hAL : A ⊆ latticeLinePts l.dir l.toLatticeIntercept)
    (hASub : A ⊆ paperRefinedCellPts hn R0 M_dir c)
    (σ' : OtherSig l.dirIdx)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0))
    (_hjLtTau : j < prefixStop (band1LineClosedRule (N := N) l) ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c' ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c').card ≠ 0)
    (hALive : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      u ∈ (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).livePts j)
    (hB2Le : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j)
    (hThinLe1 : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
      ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).hLowMax j -
        band2DelProb (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1) j
          (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u) +
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pSub j u ≤ 1)
    (hSlackAll : ∀ l' : PaperBand1LineIdx n R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l').1 < 2 →
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l') ≤
        (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l' ∧
      (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).targetRate j l' ≤ 1 ∧
      realHitProb ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).A_cur j)
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).pCell j)
        (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩
          (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).cellPts c')
        ((concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1).linePts l') < 1) :
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let rC : PaperBand1DirIdx R0 → ℝ := fun d => band1BlockTargetRate M_dir n j d.1 (c.band1Band d)
    μ.condExp ℱ j (fun ω' =>
      if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' then
        |((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A l.dirIdx σ').card : ℝ) -
          ((otherStateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A l.dirIdx σ').card : ℝ)|
      else 0) ω ≤
      2 * ∑ u ∈ st.openSet ∩ A,
        ((∑ d : PaperBand1DirIdx R0, rC d) + spec.hLowMax j + band3DelProb spec j st u + spec.pSub j u) := by
  intro spec μ ℱ st rC
  by_cases hFib : μ.fiberProb ℱ j ω = 0
  · have h0 : μ.condExp ℱ j (fun ω' =>
        if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' then
          |((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A l.dirIdx σ').card : ℝ) -
            ((otherStateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A l.dirIdx σ').card : ℝ)|
        else 0) ω = 0 := by unfold FinProbSpace.condExp; rw [ite_eq_left_iff.mpr fun h => absurd hFib h]
    rw [h0]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u hu => ?_)
    have hR0 : 0 ≤ ∑ d : PaperBand1DirIdx R0, rC d := Finset.sum_nonneg fun d _ => by
      dsimp only [rC]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
      have := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n j) d.1 (c.band1Band d)
      have := betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d.1 (c.band1Band d))
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    have hB30 : 0 ≤ band3DelProb spec j st u := (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1
    have hLow0 : 0 ≤ spec.hLowMax j := le_trans (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1 (hB2Le u hu)
    have hP0 : 0 ≤ spec.pSub j u := concretePSubGen_nonneg _ _ _ _ _ _ _ _ _ u
    linarith only [hR0, hB30, hLow0, hP0]
  have hAbsF := fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le hn R0 M_dir RB2 C0 uMax eta1
    hj c A hASub (extSig l.dirIdx false σ') ω hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
  have hAbsT := fullThreeBandKernel_oneStep_abs_stateOpenDiff_expect_le hn R0 M_dir RB2 C0 uMax eta1
    hj c A hASub (extSig l.dirIdx true σ') ω hNotAb hNonempty hALive hB2Le hThinLe1 hSlackAll
  have hPtLe : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
      (if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' then
        |((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A l.dirIdx σ').card : ℝ) -
          ((otherStateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A l.dirIdx σ').card : ℝ)|
      else 0) ≤
      |rawStateOpenDiff A (extSig l.dirIdx false σ') j ω'| +
      |rawStateOpenDiff A (extSig l.dirIdx true σ') j ω'| := by
    intro ω' hH _
    by_cases hLt1 : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω'
    · rw [ite_eq_left_iff.mpr fun h => absurd hLt1 h]
      unfold rawStateOpenDiff; simp only [hj, ↓reduceDIte]
      have hCardEq : ∀ st' : FullProcessState n (PaperBand1LineIdx n R0),
          ((otherStateLabeledOpenSet st' A l.dirIdx σ').card : ℝ) =
          ((stateLabeledOpenSet st' A (extSig l.dirIdx false σ')).card : ℝ) +
          ((stateLabeledOpenSet st' A (extSig l.dirIdx true σ')).card : ℝ) := fun st' => by
        rw [otherStateLabeledOpenSet_eq_stateLabeled st' l A hAL σ']
        cases hb : decide (st'.lineState l = 1)
        · rw [stateLabeledOpenSet_extSig_empty_of_ne st' l A hAL (b := true) (by rw [hb]; decide) σ',
              Finset.card_empty, Nat.cast_zero, add_zero]
        · rw [stateLabeledOpenSet_extSig_empty_of_ne st' l A hAL (b := false) (by rw [hb]; decide) σ',
              Finset.card_empty, Nat.cast_zero, zero_add]
      rw [hCardEq _, hCardEq _]
      have hRe : (((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A (extSig l.dirIdx false σ')).card : ℝ) +
            ((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A (extSig l.dirIdx true σ')).card : ℝ)) -
          (((stateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A (extSig l.dirIdx false σ')).card : ℝ) +
            ((stateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A (extSig l.dirIdx true σ')).card : ℝ)) =
          (((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A (extSig l.dirIdx false σ')).card : ℝ) -
            ((stateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A (extSig l.dirIdx false σ')).card : ℝ)) +
          (((stateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A (extSig l.dirIdx true σ')).card : ℝ) -
            ((stateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A (extSig l.dirIdx true σ')).card : ℝ)) := by ring
      rw [hRe]; exact abs_add_le _ _
    · rw [ite_eq_right_iff.mpr fun h => absurd h hLt1]; positivity
  have hMono : μ.condExp ℱ j (fun ω' =>
        if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' then
          |((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) A l.dirIdx σ').card : ℝ) -
            ((otherStateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hj.le⟩) A l.dirIdx σ').card : ℝ)|
        else 0) ω ≤
      μ.condExp ℱ j (fun ω' => |rawStateOpenDiff A (extSig l.dirIdx false σ') j ω'| +
        |rawStateOpenDiff A (extSig l.dirIdx true σ') j ω'|) ω := by
    unfold FinProbSpace.condExp
    rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
    apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
    refine Finset.sum_le_sum fun ω' _ => ?_
    split_ifs with hH
    · by_cases hP' : 0 < μ.prob ω'
      · exact mul_le_mul_of_nonneg_left (hPtLe ω' hH hP') hP'.le
      · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω'); simp [h0]
    · exact le_rfl
  rw [μ.condExp_add ℱ j] at hMono
  linarith only [hMono, hAbsF, hAbsT]

/-- **SINGLE SUBSTANTIAL BAND-1 LINE-CELL FREEDMAN + METZLER TAIL (`concretePaperSpecFull_band1LineSubst_single_tail`)**:
    On `markovPathSpace (fullThreeBandKernel (concretePaperSpecFull ...))`, for any Band-1 line `l` and
    live cell `c`, proves that `|st.openSet ∩ cellPts c ∩ linePts l|` stays below
    `(1 + certGloCoreRelTol) * (|cellPts c ∩ linePts l| / |cellPts c|) * (concreteQRef k c / β_d)`
    before `prefixStop rStop` and `band1LineClosedRule l`, with probability `≥ 1 - 2 * 2^{D-1} * e^{-R_F} - 2^{D-1} * N * p_bad`! -/
theorem concretePaperSpecFull_band1LineSubst_single_tail
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    (l : PaperBand1LineIdx n R0) (c : PaperRefinedCell R0) (hcLive : paperRefinedCellIsLive R0 c)
    (hCellNE : (paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).card ≠ 0)
    {B_geom M_v M_t L_ch B_raw B_scale qSl_min A_max B3_rate U_open V_max lam R_F E_drift : ℝ}
    (hBrawPos : 0 < B_raw) (hBsc0 : 0 ≤ B_scale) (hqSlPos : 0 < qSl_min)
    (hB30 : 0 ≤ B3_rate) (hU0 : 0 ≤ U_open) (hVpos : 0 < V_max) (hLamPos : 0 < lam)
    (hQSlLo : ∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ paperRefinedCellExitTick n R0 c →
      qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 (j + 1) c)
    (hRatio : R_F * (2 * (V_max + 2 * (B_raw / qSl_min + B_scale) * lam / 3)) ≤ lam ^ 2)
    (hBrawGe : B_geom + (Fintype.card (OtherDir l.dirIdx) : ℝ) + (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw)
    (hACard : ((latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c).card : ℝ) ≤ A_max)
    (hMv : ((otherBand1LinesMeeting l.dirIdx (latticeLinePts l.dir l.toLatticeIntercept ∩
        paperRefinedCellPts (by omega : 0 < n) R0 M_dir c)).card : ℝ) * (certBand1RateConst / (n : ℝ)) ≤ M_v)
    (hVarBudget :
      let N := Nat.floor (certMass * (n : ℝ))
      let B_norm : ℝ := B_raw / qSl_min + B_scale
      let stepRate : ℝ :=
        (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
        (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
      (N : ℝ) * (B_norm * (2 * U_open * stepRate + B_scale)) ≤ V_max)
    (hGoodState : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      j ≤ paperRefinedCellExitTick n R0 c →
      ∀ ω, j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
        st.aborted = false ∧
        (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
        (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
          w ∉ latticeLinePts l.dir l.toLatticeIntercept ∨ st.lineState l = 0 →
          (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
        (((st.openSet ∩ A).card : ℝ) *
          ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
        (((st.openSet ∩ A).card : ℝ) ≤
          U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ∧
        (∀ σ' : OtherSig l.dirIdx,
          |1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
           1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c| *
            ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) ≤ B_scale) ∧
        (∀ u ∈ st.openSet ∩ A,
          band2DelProb spec j st u ≤ spec.hLowMax j ∧
          (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
          band3DelProb spec j st u ≤ B3_rate) ∧
        (∀ l' : PaperBand1LineIdx n R0, (st.lineState l').1 < 2 →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') ≤
            spec.targetRate j l' ∧
          spec.targetRate j l' ≤ 1 ∧
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') < 1))
    (hDriftUpper : ∀ (k : ℕ), k ≤ Nat.floor (certMass * (n : ℝ)) →
      k ≤ paperRefinedCellExitTick n R0 c →
      ∀ ω, k ≤ prefixStop rStop ω → k < prefixStop (band1LineClosedRule (N := Nat.floor (certMass * (n : ℝ))) l) ω →
        0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1))
          (initFullState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
        let hn : 0 < n := by omega
        let N := Nat.floor (certMass * (n : ℝ))
        let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
        let rCO : ℕ → OtherDir l.dirIdx → ℝ := fun j d' => band1BlockTargetRate M_dir n j d'.1.1 (c.band1Band d'.1)
        let e := fun m τ' =>
          frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω -
            ((A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n m c τ')
        let M_m := fun m τ' => frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω
        (∑ j ∈ Finset.range k, ∑ σ' : OtherSig l.dirIdx,
          max (((e (j + 1) σ' - M_m (j + 1) σ') - (e j σ' - M_m j σ')) -
            (metzlerOp (rCO j) (e j) σ' - e j σ')) 0) ≤ E_drift)
    (hBarrierAbsorb : ∀ (k : ℕ), k < Nat.floor (certMass * (n : ℝ)) →
      k ≤ paperRefinedCellExitTick n R0 c →
      let hn : 0 < n := by omega
      let N := Nat.floor (certMass * (n : ℝ))
      let p_bad : ℝ := 2 * Real.exp (-L_ch)
      let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
      let bias : ℝ := (N : ℝ) * (A_max / qSl_min + B_scale) * p_bad
      let M_max : ℝ := (Fintype.card (OtherSig l.dirIdx) : ℝ) * (lam + bias)
      let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
      let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
      let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      let β : ℝ := band1BetaTotStep M_dir n k l.dir b
      concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c * B_tot ≤
        certGloCoreRelTol *
          (((A.card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
            (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c / β))) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    μ.probOf (fun ω => ∃ k : Fin N,
        k.1 ≤ paperRefinedCellExitTick n R0 c ∧ k.1 ≤ prefixStop rStop ω ∧
        ((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).lineState l).1 < 2 ∧
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        let β : ℝ := band1BetaTotStep M_dir n k.1 l.dir b
        let qRef := concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c
        (1 + certGloCoreRelTol) *
            (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
            (qRef / β) <
          (((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)) ≤
      2 * (Fintype.card (OtherSig l.dirIdx) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (OtherSig l.dirIdx) : ℝ) * ((N : ℝ) * p_bad) := by
  intro hn N spec μ p_bad
  let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n R0)) N
  let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
  let B_norm : ℝ := B_raw / qSl_min + B_scale
  have hBnormPos : 0 < B_norm := by dsimp only [B_norm]; positivity
  let T_c := paperRefinedCellExitTick n R0 c
  let rComb : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) N :=
    orFailureRule (ruleOrCut rStop T_c) (band1LineClosedRule (N := N) l)
  let I_comb := prefixStop rComb
  have hIAdapt : ∀ j < N, IsMeasurable ℱ j (fun ω => decide (j < I_comb ω)) := fun j hj ω₁ ω₂ hEq => by
    have hIff := decide_eq_decide.mp (prefixStop_le_isMeasurable hj.le rComb ω₁ ω₂ hEq)
    dsimp only [I_comb]
    exact decide_eq_decide.mpr (by omega)
  have hIcomb_lt_iff : ∀ (j : ℕ) (hj : j ≤ N) ω,
      j < I_comb ω ↔ j < prefixStop rStop ω ∧ j < T_c ∧
        j < prefixStop (band1LineClosedRule (N := N) l) ω := fun j hj ω => by
    dsimp only [I_comb, rComb]
    rw [prefixStop_orFailureRule, lt_min_iff, lt_prefixStop_ruleOrCut_iff rStop T_c ω hj, and_assoc]
  -- Step 1: Conditional bad-jump probability `≤ p_bad`!
  have hCondBad : ∀ (σ' : OtherSig l.dirIdx), ∀ j < N, ∀ ω, j < I_comb ω →
      μ.condExp ℱ j (badIndicator (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)) ω ≤ p_bad := by
    intro σ' j hj ω hjI
    have hBoth := (hIcomb_lt_iff j hj.le ω).mp hjI
    rcases hGoodState j hj hBoth.2.1.le ω hBoth.1 with ⟨hNA, hNE, hGeom, hMt, _, hSc, _, _⟩
    have hBase := condExp_observableOtherBad_le hn R0 M_dir RB2 C0 uMax eta1 B_raw B_scale qSl_min
      (2 * M_v + L_ch) (2 * M_t + L_ch) 1 1 hBrawPos.le hBsc0 hqSlPos zero_le_one zero_le_one
      l c A Finset.inter_subset_left σ' hj ω
      (hQSlLo j hj (Nat.succ_le_of_lt hBoth.2.1)) (hSc σ') hNA hNE hBoth.2.2
      (fun c' hc' w hw hNoC => le_trans (by have hG := hGeom c' hc' w hw hNoC; linarith only [hG]) hBrawGe)
    -- Bound the virtual sum over `otherBand1LinesMeeting l.dirIdx A` by `M_v` and thinning sum by `M_t`!
    have hCh : Real.exp ((Real.exp 1 - 1) * (∑ l' ∈ otherBand1LinesMeeting l.dirIdx A,
          pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l') - 1 * (2 * M_v + L_ch)) +
        Real.exp ((Real.exp 1 - 1) * (∑ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
          pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u) - 1 * (2 * M_t + L_ch)) ≤ p_bad := by
      have hVirtSum : (∑ l' ∈ otherBand1LinesMeeting l.dirIdx A,
            pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l') ≤ M_v := by
        calc _ ≤ ∑ l' ∈ otherBand1LinesMeeting l.dirIdx A, (certBand1RateConst / (n : ℝ)) := by
              refine Finset.sum_le_sum fun l' _ => ?_
              have hT0 : 0 ≤ spec.targetRate j l' := by
                let b' : ℤ := Int.ediv (l'.paperIntercept * (M_dir : ℤ)) (n : ℤ)
                change 0 ≤ band1BlockTargetRate M_dir n j l'.dir b'
                unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
                have := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n j) l'.dir b'
                have := betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j l'.dir b')
                have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
                positivity
              have hP : pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l' ≤ spec.targetRate j l' := by
                unfold pVirtOfState; split_ifs
                · have hB := realHitProb_bounds (spec.A_cur j) (spec.pCell j)
                    (fun c' => (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ spec.cellPts c') (spec.linePts l')
                    (spec.hp0 j) (spec.hpSum j).le
                  exact virtualHitProb_le_target_local hT0 hB.1 hB.2
                · exact hT0
              exact le_trans hP (concreteTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hj.le l')
          _ = ((otherBand1LinesMeeting l.dirIdx A).card : ℝ) * (certBand1RateConst / (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ M_v := hMv
      have hThinSum : (∑ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
            pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u) ≤ M_t := by
        calc _ ≤ ∑ _u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
              ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) := by
              refine Finset.sum_le_sum fun u _ => ?_
              have h1 : pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u ≤ spec.hLowMax j + spec.pSub j u := by
                have hLow0 : 0 ≤ spec.hLowMax j := by
                  change 0 ≤ concreteHLowMax C0 uMax eta1 n j; unfold concreteHLowMax
                  have := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn); positivity
                have hP0 : 0 ≤ spec.pSub j u := concretePSubGen_nonneg _ _ _ _ _ _ _ _ _ u
                have hB20 : 0 ≤ band2DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u :=
                  (realHitProb_bounds _ _ _ _ (spec.hp0 j) (spec.hpSum j).le).1
                unfold pThinOfState; split_ifs
                · refine le_trans (min_le_right _ _) (max_le (by linarith only [hLow0, hP0]) ?_)
                  have hM0 : max 0 (spec.hLowMax j - band2DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u) ≤ spec.hLowMax j :=
                    max_le hLow0 (by linarith only [hB20])
                  linarith only [hM0]
                · linarith only [hLow0, hP0]
              have h2 : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                concretePSub_le_const hn3 R0 M_dir RB2 hj.le u
              have hEq : spec.hLowMax j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
                  (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
                change concreteHLowMax C0 uMax eta1 n j + _ = _; unfold concreteHLowMax; ring
              linarith only [h1, h2, hEq]
          _ = (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A).card : ℝ) *
              ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ M_t := hMt
      have he1Lt2 : Real.exp 1 - 1 ≤ 2 := by linarith only [Real.exp_one_lt_d9]
      have he1NN : 0 ≤ Real.exp 1 - 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hV0 : 0 ≤ ∑ l' ∈ otherBand1LinesMeeting l.dirIdx A, pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l' :=
        Finset.sum_nonneg fun l' _ => (pVirtOfState_bounds spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l').1
      have hT0 : 0 ≤ ∑ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A, pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u :=
        Finset.sum_nonneg fun u _ => (pThinOfState_bounds spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u).1
      have hE1 : Real.exp ((Real.exp 1 - 1) * (∑ l' ∈ otherBand1LinesMeeting l.dirIdx A,
            pVirtOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) l') - 1 * (2 * M_v + L_ch)) ≤ Real.exp (-L_ch) :=
        Real.exp_le_exp.mpr (by nlinarith only [hVirtSum, he1Lt2, he1NN, hV0])
      have hE2 : Real.exp ((Real.exp 1 - 1) * (∑ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ A,
            pThinOfState spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u) - 1 * (2 * M_t + L_ch)) ≤ Real.exp (-L_ch) :=
        Real.exp_le_exp.mpr (by nlinarith only [hThinSum, he1Lt2, he1NN, hT0])
      dsimp only [p_bad]; linarith only [hE1, hE2]
    exact le_trans hBase hCh
  -- Step 2: Two-sided Freedman tail for `truncFrozenOtherDoob`!
  let Mt : OtherSig l.dirIdx → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun σ' k ω => truncFrozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm k ω
  let MtNeg : OtherSig l.dirIdx → ℕ → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → ℝ :=
    fun σ' k ω => -Mt σ' k ω
  have hMtZero : ∀ σ' ω, Mt σ' 0 ω = 0 := fun _ _ => by simp [Mt, truncFrozenOtherDoob]
  have hMtStep : ∀ σ' j ω, Mt σ' (j + 1) ω - Mt σ' j ω =
      centeredTruncation μ ℱ j (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
        (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω := fun σ' j ω => by
    dsimp only [Mt]; unfold truncFrozenOtherDoob; rw [Finset.sum_range_succ]; ring
  have hMtMeas : ∀ σ' k, k ≤ N → IsMeasurable ℱ k (Mt σ' k) := fun σ' k hk ω₁ ω₂ hEq => by
    dsimp only [Mt]; unfold truncFrozenOtherDoob
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjLt : j < k := Finset.mem_range.mp hj
    have hDiffEq : frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω₁ =
        frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω₂ := by
      unfold frozenOtherDiff
      rw [isMeasurable_mono hjLt (frozenOtherOpen_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 l c A σ' (j + 1) (le_trans hjLt hk)) ω₁ ω₂ hEq,
          isMeasurable_mono hjLt.le (frozenOtherOpen_isMeasurable hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j (le_trans hjLt.le hk)) ω₁ ω₂ hEq]
    have hCondEq := isMeasurable_mono hjLt.le (FinProbSpace.condExp_isMeasurable μ ℱ j
      (goodPart (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
        (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j))) ω₁ ω₂ hEq
    unfold centeredTruncation; rw [hCondEq]; unfold goodPart observableOtherBad; rw [hDiffEq]
  have hCapMt : ∀ σ', ∀ j < N, ∀ ω, j < I_comb ω → |Mt σ' (j + 1) ω - Mt σ' j ω| ≤ 2 * B_norm := fun σ' j _ ω _ => by
    rw [hMtStep σ' j ω]
    exact centeredTruncation_cap μ ℱ j _ _ ω hBnormPos.le (fun x hx => not_lt.mp hx)
  have hQuadMt : ∀ σ', ∀ k ≤ N, ∀ ω, k ≤ I_comb ω →
      (∑ j ∈ Finset.range k,
        if j < I_comb ω then μ.condExp ℱ j (fun ω' => (Mt σ' (j + 1) ω' - Mt σ' j ω') ^ 2) ω else 0) ≤ V_max := by
    intro σ' k hkN ω hkI
    let stepRate : ℝ :=
      (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
      (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
    have hStepRateNN : 0 ≤ stepRate := by
      dsimp only [stepRate]; have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have h1 := certBand1RateConst_pos.le; unfold certAlphaDiscDerivMax; positivity
    have hPerJ : ∀ j ∈ Finset.range k,
        (if j < I_comb ω then μ.condExp ℱ j (fun ω' => (Mt σ' (j + 1) ω' - Mt σ' j ω') ^ 2) ω else 0) ≤
        B_norm * (2 * U_open * stepRate + B_scale) := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hjN : j < N := lt_of_lt_of_le hjk hkN
      have hjI : j < I_comb ω := lt_of_lt_of_le hjk hkI
      rw [ite_eq_left_iff.mpr fun h => absurd hjI h]
      have hBoth := (hIcomb_lt_iff j hjN.le ω).mp hjI
      rcases hGoodState j hjN hBoth.2.1.le ω hBoth.1 with ⟨hNA, hNE, _, _, hOpenU, hSc, hSite, hSl⟩
      have hVar1 : μ.condExp ℱ j (fun ω' => (Mt σ' (j + 1) ω' - Mt σ' j ω') ^ 2) ω ≤
          μ.condExp ℱ j (fun ω' => goodPart
            (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
            (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω' ^ 2) ω := by
        have hEqFn : (fun ω' => (Mt σ' (j + 1) ω' - Mt σ' j ω') ^ 2) =
            (fun ω' => centeredTruncation μ ℱ j _ _ ω' ^ 2) := funext fun ω' => by rw [hMtStep σ' j ω']
        rw [hEqFn]; exact centeredTruncation_variance_le μ ℱ j _ _ ω
      let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
      let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
      have hq1Pos : 0 < q1 := Real.exp_pos _
      have hq0Pos : 0 < q0 := Real.exp_pos _
      by_cases hFib : μ.fiberProb ℱ j ω = 0
      · have h0 : μ.condExp ℱ j (fun ω' => (Mt σ' (j + 1) ω' - Mt σ' j ω') ^ 2) ω = 0 := by
          unfold FinProbSpace.condExp; rw [ite_eq_left_iff.mpr fun h => absurd hFib h]
        rw [h0]; positivity
      have hPtSq : ∀ ω', ℱ.hist j ω' = ℱ.hist j ω → 0 < μ.prob ω' →
          goodPart (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
            (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω' ^ 2 ≤
          B_norm * ((1 / q1) * (if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' then
              |((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) -
                ((otherStateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)|
            else 0) + B_scale) := by
        intro ω' hH _
        have hGoodSq : goodPart (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
            (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω' ^ 2 ≤
            B_norm * |frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω'| := by
          unfold goodPart observableOtherBad
          by_cases hB : B_norm < |frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω'|
          · rw [ite_eq_left_iff.mpr fun h => absurd hB h, zero_pow (by norm_num)]; exact mul_nonneg hBnormPos.le (abs_nonneg _)
          · rw [ite_eq_right_iff.mpr fun h => absurd h hB, ← sq_abs]; push Not at hB
            have hAbsNN : 0 ≤ |frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω'| := abs_nonneg _
            nlinarith only [hB, hAbsNN]
        refine le_trans hGoodSq (mul_le_mul_of_nonneg_left ?_ hBnormPos.le)
        have hLt' : j < prefixStop (band1LineClosedRule (N := N) l) ω' := by
          have hIff := decide_eq_decide.mp (prefixStop_le_isMeasurable hjN.le (band1LineClosedRule (N := N) l) ω' ω hH)
          omega
        by_cases hLt1' : j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω'
        · rw [ite_eq_left_iff.mpr fun h => absurd hLt1' h]
          have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩ = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ :=
            agree_of_pathFiltration_eq hjN.le hH ⟨j, Nat.lt_succ_of_le hjN.le⟩ le_rfl
          have hDiffEq : frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω' =
              (1 / q1) * (((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) -
                ((otherStateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)) +
              (1 / q1 - 1 / q0) * ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) := by
            unfold frozenOtherDiff
            rw [frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω' (j + 1) (Nat.succ_le_of_lt hjN) hLt1',
                frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω' j hjN.le hLt', hAtJ]
            change ((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) / q1 -
              ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) / q0 = _
            field_simp [hq1Pos.ne', hq0Pos.ne']; ring
          rw [hDiffEq]; refine le_trans (abs_add_le _ _) ?_
          have hAbsC : |((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)| =
              ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hq1Pos), hAbsC]
          have hSc' : |1 / q1 - 1 / q0| *
              ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) ≤ B_scale := hSc σ'
          linarith only [hSc']
        · rw [ite_eq_right_iff.mpr fun h => absurd h hLt1']
          have hZ : frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω' = 0 := by
            unfold frozenOtherDiff; rw [frozenOtherOpen_eq_of_not_lt _ _ _ _ _ _ _ _ _ _ _ ω' j hLt1', sub_self]
          rw [hZ, abs_zero]; positivity
      have hCE1 : μ.condExp ℱ j (fun ω' => goodPart
            (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
            (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω' ^ 2) ω ≤
          B_norm * ((1 / q1) * μ.condExp ℱ j (fun ω' =>
            if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' then
              |((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) -
                ((otherStateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)|
            else 0) ω + B_scale) := by
        have hMonoF : μ.condExp ℱ j (fun ω' => goodPart
              (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
              (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω' ^ 2) ω ≤
            μ.condExp ℱ j (fun ω' => B_norm * ((1 / q1) * (if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' then
              |((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) -
                ((otherStateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)|
            else 0) + B_scale)) ω := by
          unfold FinProbSpace.condExp
          rw [ite_eq_right_iff.mpr fun h => absurd h hFib, ite_eq_right_iff.mpr fun h => absurd h hFib]
          apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun ω' _ => by split_ifs; exact μ.prob_nonneg ω'; exact le_rfl)
          refine Finset.sum_le_sum fun ω' _ => ?_
          split_ifs with hH
          · by_cases hP' : 0 < μ.prob ω'
            · exact mul_le_mul_of_nonneg_left (hPtSq ω' hH hP') hP'.le
            · have h0 : μ.prob ω' = 0 := le_antisymm (not_lt.mp hP') (μ.prob_nonneg ω'); simp [h0]
          · exact le_rfl
        rw [μ.condExp_const_mul ℱ j, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j,
            μ.condExp_const ℱ j B_scale ω hFib] at hMonoF
        exact hMonoF
      have hAbsExp := fullThreeBandKernel_oneStep_abs_otherOpenDiff_expect_le hn R0 M_dir RB2 C0 uMax eta1
        hjN l c A Finset.inter_subset_left Finset.inter_subset_right σ' ω hBoth.2.2 hNA hNE
        (fun u hu => mem_concreteLivePts_of_le_exitTick hn R0 M_dir hcLive hBoth.2.1.le
          (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).2)
        (fun u hu => (hSite u hu).1) (fun u hu => (hSite u hu).2.1) hSl
      have hSiteSum : (∑ u ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A,
            ((∑ d' : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d'.1 (c.band1Band d')) +
              spec.hLowMax j + band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) u + spec.pSub j u)) ≤
          (((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) * stepRate := by
        calc _ ≤ ∑ _u ∈ (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A, stepRate := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hSumD : (∑ d' : PaperBand1DirIdx R0, band1BlockTargetRate M_dir n j d'.1 (c.band1Band d')) ≤
                  (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
                calc _ ≤ ∑ _d' : PaperBand1DirIdx R0, certBand1RateConst / (n : ℝ) :=
                      Finset.sum_le_sum fun d' _ =>
                        band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize hjN.le d' _
                  _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hPSubU : spec.pSub j u ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) :=
                concretePSub_le_const hn3 R0 M_dir RB2 hjN.le u
              have hLowEq : spec.hLowMax j + certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)) =
                  (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) := by
                change concreteHLowMax C0 uMax eta1 n j + _ = _; unfold concreteHLowMax; ring
              dsimp only [stepRate]; linarith only [hSumD, hPSubU, (hSite u hu).2.2, hLowEq]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hScaleAbs : (1 / q1) * μ.condExp ℱ j (fun ω' =>
            if j + 1 < prefixStop (band1LineClosedRule (N := N) l) ω' then
              |((otherStateLabeledOpenSet (ω' ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) -
                ((otherStateLabeledOpenSet (ω' ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)|
            else 0) ω ≤ 2 * U_open * stepRate := by
        calc _ ≤ (1 / q1) * (2 * ((((ω ⟨j, Nat.lt_succ_of_le hjN.le⟩).openSet ∩ A).card : ℝ) * stepRate)) :=
              mul_le_mul_of_nonneg_left (le_trans hAbsExp (mul_le_mul_of_nonneg_left hSiteSum (by norm_num))) (by positivity)
          _ ≤ (1 / q1) * (2 * ((U_open * q1) * stepRate)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOpenU hStepRateNN) (by norm_num)) (by positivity)
          _ = 2 * U_open * stepRate := by field_simp [hq1Pos.ne']
      exact le_trans hVar1 (le_trans hCE1 (mul_le_mul_of_nonneg_left (add_le_add hScaleAbs le_rfl) hBnormPos.le))
    calc _ ≤ ∑ _j ∈ Finset.range k, (B_norm * (2 * U_open * stepRate + B_scale)) := Finset.sum_le_sum hPerJ
      _ = (k : ℝ) * (B_norm * (2 * U_open * stepRate + B_scale)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (B_norm * (2 * U_open * stepRate + B_scale)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) (by positivity)
      _ ≤ V_max := hVarBudget
  have hPosTail := stopped_freedman_firstFailure_bound μ ℱ N I_comb hIAdapt Mt hMtZero hMtMeas
    (by positivity) hVpos hLamPos hRatio
    (fun σ' j _ ω _ => by
      have hFn : (fun ω' => Mt σ' (j + 1) ω' - Mt σ' j ω') =
          centeredTruncation μ ℱ j (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
            (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) := funext fun ω' => hMtStep σ' j ω'
      rw [hFn, centeredTruncation_condExp_zero])
    (fun σ' j hj ω hjI => le_trans (le_abs_self _) (hCapMt σ' j hj ω hjI)) hQuadMt
  have hNegTail := stopped_freedman_firstFailure_bound μ ℱ N I_comb hIAdapt MtNeg
    (fun σ' ω => by dsimp only [MtNeg]; rw [hMtZero]; ring)
    (fun σ' k hk ω₁ ω₂ hH => by dsimp only [MtNeg]; rw [hMtMeas σ' k hk ω₁ ω₂ hH])
    (by positivity) hVpos hLamPos hRatio
    (fun σ' j _ ω _ => by
      have hFn : (fun ω' => MtNeg σ' (j + 1) ω' - MtNeg σ' j ω') =
          fun ω' => (-1 : ℝ) * centeredTruncation μ ℱ j
            (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
            (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω' := funext fun ω' => by
        dsimp only [MtNeg]; linarith only [hMtStep σ' j ω']
      rw [hFn, μ.condExp_const_mul ℱ j, centeredTruncation_condExp_zero, mul_zero])
    (fun σ' j hj ω hjI => by
      have hEq : MtNeg σ' (j + 1) ω - MtNeg σ' j ω = -(Mt σ' (j + 1) ω - Mt σ' j ω) := by dsimp only [MtNeg]; ring
      rw [hEq]; exact le_trans (neg_le_abs _) (hCapMt σ' j hj ω hjI))
    (fun σ' k hk ω hkI => by
      have hSq : ∀ j, (fun ω' => (MtNeg σ' (j + 1) ω' - MtNeg σ' j ω') ^ 2) =
          (fun ω' => (Mt σ' (j + 1) ω' - Mt σ' j ω') ^ 2) := fun j => funext fun ω' => by dsimp only [MtNeg]; ring
      simp_rw [hSq]; exact hQuadMt σ' k hk ω hkI)
  have hBadUnion : μ.probOf (fun ω => ∃ σ' : OtherSig l.dirIdx, ∃ j < N, j < I_comb ω ∧
        observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j ω) ≤
      (Fintype.card (OtherSig l.dirIdx) : ℝ) * ((N : ℝ) * p_bad) := by
    calc _ ≤ ∑ σ' : OtherSig l.dirIdx, μ.probOf (fun ω => ∃ j < N, j < I_comb ω ∧
              observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j ω) := μ.probOf_exists_univ_le _
      _ ≤ ∑ _σ' : OtherSig l.dirIdx, (N : ℝ) * p_bad :=
            Finset.sum_le_sum fun σ' _ => probOf_exists_stopped_bad_le μ ℱ N I_comb hIAdapt _
              (by dsimp only [p_bad]; positivity) (hCondBad σ')
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Step 3: Deterministic combination via `metzler_2D_upper_doob_bound` on `OtherDir l.dirIdx`!
  let bias : ℝ := (N : ℝ) * (A_max / qSl_min + B_scale) * p_bad
  have hBiasNN : 0 ≤ bias := by
    have hA0 : 0 ≤ A_max := le_trans (Nat.cast_nonneg _) hACard
    dsimp only [bias, p_bad]; positivity
  have hCombine : μ.probOf (fun ω => ∃ k : Fin N,
        k.1 ≤ T_c ∧ k.1 ≤ prefixStop rStop ω ∧
        ((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).lineState l).1 < 2 ∧
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        let β : ℝ := band1BetaTotStep M_dir n k.1 l.dir b
        let qRef := concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c
        (1 + certGloCoreRelTol) *
            (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
            (qRef / β) <
          (((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)) ≤
      μ.probOf (fun ω =>
        (∃ σ' : OtherSig l.dirIdx, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ Mt σ' k ω) ∨
        (∃ σ' : OtherSig l.dirIdx, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ MtNeg σ' k ω) ∨
        (∃ σ' : OtherSig l.dirIdx, ∃ j < N, j < I_comb ω ∧
          observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j ω)) := by
    unfold FinProbSpace.probOf
    refine Finset.sum_le_sum fun ω _ => ?_
    dsimp only
    by_cases hP : 0 < μ.prob ω
    · split_ifs with hL hR
      · exact le_rfl
      · exact False.elim (by
          have hGood := hR
          push Not at hGood
          rcases hL with ⟨k, hkTc, hkI, hLineOpen, hStrict⟩
          have hkN : k.1 ≤ N := k.2.le
          -- First: `A` must be nonempty (otherwise LHS ≥ 0 while RHS = 0!)
          have hANE : A.Nonempty := by
            by_contra hAE; rw [Finset.not_nonempty_iff_eq_empty] at hAE
            have hCard0 : ((ω ⟨k.1, Nat.lt_succ_of_le hkN⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have huA : u ∈ A := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).2⟩
              rw [hAE] at huA; exact Finset.notMem_empty u huA
            rw [hCard0, Nat.cast_zero] at hStrict
            have hTol0 := certGloCoreRelTol_pos.le
            have hQ0 : 0 ≤ concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c := by
              unfold concreteQRef concreteQRefGen concreteQHatGen concreteQSlHatGen
              exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le)
            have hβ0 : 0 < band1BetaTotStep M_dir n k.1 l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)) :=
              betaTotOf_band1ParamOfLoad_pos _
            have hLHS0 : 0 ≤ (1 + certGloCoreRelTol) *
                (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
                (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c /
                  band1BetaTotStep M_dir n k.1 l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))) := by positivity
            linarith only [hStrict, hLHS0]
          -- Second: `k.1 < prefixStop (band1LineClosedRule l) ω` because `(ω k).lineState l < 2` and `lineState` is monotone!
          have hkLtTau : k.1 < prefixStop (band1LineClosedRule (N := N) l) ω := by
            by_contra hCl; push Not at hCl
            rcases (firstFailure_le_iff (fun i => band1LineClosedRule (N := N) l i (pathPrefix ω i))
              ⟨k.1, Nat.lt_succ_of_le hkN⟩).mp hCl with ⟨j₀, hj0k, hj0Eq2⟩
            unfold band1LineClosedRule at hj0Eq2
            have hPt : pathPrefix ω j₀ (Fin.last j₀.1) = ω j₀ := by unfold pathPrefix; congr 1
            rw [hPt] at hj0Eq2
            have hMono := fun (j : Fin N) => (markovPathSpace_step_lineState spec ω hP j l).1
            -- Induction from `j₀.1` to `k.1` proves `2 ≤ ((ω k).lineState l).1`!
            have hGe2 : 2 ≤ ((ω ⟨k.1, Nat.lt_succ_of_le hkN⟩).lineState l).1 := by
              have hInd : ∀ m : ℕ, j₀.1 ≤ m → (hm : m ≤ N) → 2 ≤ ((ω ⟨m, Nat.lt_succ_of_le hm⟩).lineState l).1 := by
                intro m hjm
                induction m, hjm using Nat.le_induction with
                | base => intro _; have hFin : (⟨j₀.1, _⟩ : Fin (N + 1)) = j₀ := Fin.ext rfl; rw [hFin, hj0Eq2]; decide
                | succ t hjt ih =>
                    intro ht1
                    have htLt : t < N := Nat.lt_of_succ_le ht1
                    have hStep := hMono ⟨t, htLt⟩
                    have hCast : (⟨t, htLt⟩ : Fin N).castSucc = ⟨t, Nat.lt_succ_of_le htLt.le⟩ := Fin.ext rfl
                    have hSucc : (⟨t, htLt⟩ : Fin N).succ = ⟨t + 1, Nat.lt_succ_of_le ht1⟩ := Fin.ext rfl
                    rw [hCast, hSucc] at hStep
                    exact le_trans (ih htLt.le) hStep
              exact hInd k.1 (Fin.le_iff_val_le_val.mp hj0k) hkN
            omega
          have hkIcomb : k.1 ≤ I_comb ω := by
            dsimp only [I_comb, rComb]; rw [prefixStop_orFailureRule]
            exact le_min (le_prefixStop_ruleOrCut_of_le rStop T_c ω hkN hkTc hkI) hkLtTau.le
          -- Bound `|M_m σ' m ω| ≤ lam + bias` for all `σ'` and `m ≤ k.1`!
          have hMLBd : ∀ σ' : OtherSig l.dirIdx, ∀ m ≤ k.1,
              |frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' m ω| ≤ lam + bias := by
            intro σ' m hmk
            have hmN : m ≤ N := le_trans hmk hkN
            have hmI : m ≤ I_comb ω := le_trans hmk hkIcomb
            have hMtAbs : |Mt σ' m ω| ≤ lam := abs_le.mpr
              ⟨by linarith only [hGood.2.1 σ' m hmN hmI], (hGood.1 σ' m hmN hmI).le⟩
            have hDiffLe : |Mt σ' m ω - frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' m ω| ≤ bias := by
              have hSumEq : Mt σ' m ω - frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' m ω =
                  ∑ j ∈ Finset.range m,
                    (centeredTruncation μ ℱ j
                        (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
                        (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω -
                      (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω -
                        μ.condExp ℱ j (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω)) := by
                dsimp only [Mt]; unfold truncFrozenOtherDoob frozenOtherDoob; dsimp only; rw [← Finset.sum_sub_distrib]
              rw [hSumEq]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              have hPerJ : ∀ j ∈ Finset.range m,
                  |centeredTruncation μ ℱ j
                      (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
                      (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω -
                    (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j ω -
                      μ.condExp ℱ j (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω)| ≤
                  (A_max / qSl_min + B_scale) * p_bad := by
                intro j hj
                have hjm : j < m := Finset.mem_range.mp hj
                have hjN : j < N := lt_of_lt_of_le hjm hmN
                have hjI : j < I_comb ω := lt_of_lt_of_le hjm hmI
                have hBoth := (hIcomb_lt_iff j hjN.le ω).mp hjI
                rcases hGoodState j hjN hBoth.2.1.le ω hBoth.1 with ⟨_, _, _, _, _, hSc, _, _⟩
                have hA0 : 0 ≤ A_max := le_trans (Nat.cast_nonneg _) hACard
                have hBiasJ := centeredTruncation_raw_bias_le_fiber μ ℱ j
                  (observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j)
                  (frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j) ω
                  (hGood.2.2 σ' j hjN hjI) (M := A_max / qSl_min + B_scale) (by
                    intro x hH _
                    have hLtX : j < prefixStop (band1LineClosedRule (N := N) l) x := by
                      have hIff := decide_eq_decide.mp (prefixStop_le_isMeasurable hjN.le (band1LineClosedRule (N := N) l) x ω hH)
                      omega
                    by_cases hLt1X : j + 1 < prefixStop (band1LineClosedRule (N := N) l) x
                    · have hAtJ : x ⟨j, Nat.lt_succ_of_le hjN.le⟩ = ω ⟨j, Nat.lt_succ_of_le hjN.le⟩ :=
                        agree_of_pathFiltration_eq hjN.le hH ⟨j, Nat.lt_succ_of_le hjN.le⟩ le_rfl
                      let q1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c
                      let q0 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                        certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c
                      have hq1Pos : 0 < q1 := Real.exp_pos _
                      have hq0Pos : 0 < q0 := Real.exp_pos _
                      have hDiffEq : frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j x =
                          (1 / q1) * (((otherStateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) -
                            ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)) +
                          (1 / q1 - 1 / q0) * ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) := by
                        unfold frozenOtherDiff
                        rw [frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ x (j + 1) (Nat.succ_le_of_lt hjN) hLt1X,
                            frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ x j hjN.le hLtX, hAtJ]
                        change ((otherStateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) / q1 -
                          ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) / q0 = _
                        field_simp [hq1Pos.ne', hq0Pos.ne']; ring
                      rw [hDiffEq]; refine le_trans (abs_add_le _ _) ?_
                      have hAbsC0 : |((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)| =
                          ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) :=
                        abs_of_nonneg (Nat.cast_nonneg _)
                      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hq1Pos), hAbsC0]
                      have hC1 : ((otherStateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) ≤ A_max :=
                        le_trans (Nat.cast_le.mpr (Finset.card_le_card fun u hu => (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).2)) hACard
                      have hC0 : ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) ≤ A_max :=
                        le_trans (Nat.cast_le.mpr (Finset.card_le_card fun u hu => (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).2)) hACard
                      have hAbsD : |((otherStateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) -
                            ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)| ≤ A_max := by
                        have h01 : (0 : ℝ) ≤ ((otherStateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) := Nat.cast_nonneg _
                        have h00 : (0 : ℝ) ≤ ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) := Nat.cast_nonneg _
                        rw [abs_le]; constructor <;> linarith only [hC1, hC0, h01, h00]
                      have hT1 : (1 / q1) * |((otherStateLabeledOpenSet (x ⟨j + 1, Nat.succ_lt_succ hjN⟩) A l.dirIdx σ').card : ℝ) -
                            ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ)| ≤ A_max / qSl_min := by
                        calc _ ≤ (1 / q1) * A_max := mul_le_mul_of_nonneg_left hAbsD (by positivity)
                          _ = A_max / q1 := by ring
                          _ ≤ A_max / qSl_min := div_le_div_of_nonneg_left hA0 hqSlPos (hQSlLo j hjN (Nat.succ_le_of_lt hBoth.2.1))
                      have hSc' : |1 / q1 - 1 / q0| *
                          ((otherStateLabeledOpenSet (ω ⟨j, Nat.lt_succ_of_le hjN.le⟩) A l.dirIdx σ').card : ℝ) ≤ B_scale := hSc σ'
                      linarith only [hT1, hSc']
                    · have hZ : frozenOtherDiff (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' j x = 0 := by
                        unfold frozenOtherDiff; rw [frozenOtherOpen_eq_of_not_lt _ _ _ _ _ _ _ _ _ _ _ x j hLt1X, sub_self]
                      rw [hZ, abs_zero]; positivity)
                exact le_trans hBiasJ (mul_le_mul_of_nonneg_left (hCondBad σ' j hjN ω hjI) (by positivity))
              calc _ ≤ ∑ _j ∈ Finset.range m, ((A_max / qSl_min + B_scale) * p_bad) := Finset.sum_le_sum hPerJ
                _ = (m : ℝ) * ((A_max / qSl_min + B_scale) * p_bad) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ (N : ℝ) * ((A_max / qSl_min + B_scale) * p_bad) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmN) (by
                    have hA0 : 0 ≤ A_max := le_trans (Nat.cast_nonneg _) hACard; dsimp only [p_bad]; positivity)
                _ = bias := by dsimp only [bias]; ring
            have hTriM : |frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' m ω| ≤
                |Mt σ' m ω| + |Mt σ' m ω - frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' m ω| := by
              have hEq : frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' m ω =
                  Mt σ' m ω - (Mt σ' m ω - frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' m ω) := by ring
              conv_lhs => rw [hEq]
              exact abs_sub _ _
            linarith only [hTriM, hMtAbs, hDiffLe]
          -- Apply `metzler_2D_upper_doob_bound` on `OtherDir l.dirIdx`!
          have hInit0 : ω 0 = initFullState n (PaperBand1LineIdx n R0) := by
            by_contra hne
            have hProd0 : μ.prob ω = 0 := by
              change (if ω 0 = initFullState n (PaperBand1LineIdx n R0) then (1 : ℝ) else 0) * _ = 0
              rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_mul]
            rw [hProd0] at hP; exact lt_irrefl 0 hP
          let rFn : ℕ → OtherDir l.dirIdx → ℝ := fun j d' => band1BlockTargetRate M_dir n j d'.1.1 (c.band1Band d'.1)
          let e : ℕ → OtherSig l.dirIdx → ℝ := fun m τ' =>
            frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω -
            ((A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n m c τ')
          let M_m : ℕ → OtherSig l.dirIdx → ℝ := fun m τ' =>
            frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω
          let δFn : ℕ → OtherSig l.dirIdx → ℝ := fun j σ' =>
            max (((e (j + 1) σ' - M_m (j + 1) σ') - (e j σ' - M_m j σ')) - (metzlerOp (rFn j) (e j) σ' - e j σ')) 0
          have he0 : ∀ σ' : OtherSig l.dirIdx, e 0 σ' = 0 := fun σ' => by
            dsimp only [e]; unfold frozenOtherOpen
            simp only [Nat.zero_le, ↓reduceDIte]
            have hQSl0 : concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 0 c = 1 := by
              unfold concreteQSlHatGen concreteAlphaTotGen; simp
            rw [hQSl0, div_one, otherBand1SigProbStep_zero]
            have hIdx0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 := rfl
            rw [hIdx0, hInit0]
            have hSiteInit : ∀ u, restrictSig l.dirIdx (siteStateSig (initFullState n (PaperBand1LineIdx n R0)) u) =
                (fun _ => false) := fun u => by funext d'; unfold restrictSig siteStateSig initFullState; simp
            have hOpenInit : (initFullState n (PaperBand1LineIdx n R0)).openSet ∩ A = A := by unfold initFullState; simp
            by_cases hAllF : σ' = (fun _ => false)
            · rw [ite_eq_left_iff.mpr fun h => absurd hAllF h, mul_one]
              have hFilt : otherStateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) A l.dirIdx σ' = A := by
                unfold otherStateLabeledOpenSet; rw [hOpenInit]; ext u; simp [hSiteInit u, hAllF]
              rw [hFilt, sub_self]
            · rw [ite_eq_right_iff.mpr fun h => absurd h hAllF, mul_zero]
              have hFilt : otherStateLabeledOpenSet (initFullState n (PaperBand1LineIdx n R0)) A l.dirIdx σ' = ∅ := by
                unfold otherStateLabeledOpenSet; rw [hOpenInit]
                ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro _ hEq; exact hAllF (hEq.symm.trans (hSiteInit u))
              rw [hFilt, Finset.card_empty, Nat.cast_zero, sub_zero]
          have hM0 : ∀ σ' : OtherSig l.dirIdx, M_m 0 σ' = 0 := fun _ => by dsimp only [M_m]; unfold frozenOtherDoob; simp
          have hr0 : ∀ j < k.1, ∀ d' : OtherDir l.dirIdx, 0 ≤ rFn j d' := fun j _ d' => by
            dsimp only [rFn]; unfold band1BlockTargetRate band1BlockTargetRateGen band1BetaTotStepGen
            have := band1TildeLambdaGen_pos (gridTreeGet certStageGrid) (gridTreeGet certValGrid) M_dir (certStageOfStep n j) d'.1.1 (c.band1Band d'.1)
            have := betaTotOf_band1ParamOfLoad_pos (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n j d'.1.1 (c.band1Band d'.1))
            have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity
          have hrSumJ : ∀ j < k.1, (∑ d' : OtherDir l.dirIdx, rFn j d') ≤
              (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := fun j hj => by
            have hDm1 : (Fintype.card (OtherDir l.dirIdx) : ℝ) ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) := by
              exact_mod_cast Fintype.card_subtype_le _
            have hRc0 : 0 ≤ certBand1RateConst / (n : ℝ) := div_nonneg certBand1RateConst_pos.le (Nat.cast_nonneg n)
            calc _ ≤ ∑ _d' : OtherDir l.dirIdx, certBand1RateConst / (n : ℝ) :=
                  Finset.sum_le_sum fun d' _ =>
                    band1BlockTargetRate_le_of_dirCap hn hM hDiv80k hDirCap hMSize hnSize (le_trans hj.le hkN) d'.1 _
              _ = (Fintype.card (OtherDir l.dirIdx) : ℝ) * (certBand1RateConst / (n : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              _ ≤ _ := mul_le_mul_of_nonneg_right hDm1 hRc0
          have hrSum1 : ∀ j < k.1, (∑ d' : OtherDir l.dirIdx, rFn j d') ≤ 1 := fun j hj => by
            have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            calc _ ≤ (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) := hrSumJ j hj
              _ = ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst) / (n : ℝ) := by ring
              _ ≤ (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hnDir hnPos.le
              _ = 1 := div_self hnPos.ne'
          let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
          let M_max : ℝ := (Fintype.card (OtherSig l.dirIdx) : ℝ) * (lam + bias)
          let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
          have hMmaxNN : 0 ≤ M_max := by dsimp only [M_max]; positivity
          have hMBd : ∀ m ≤ k.1, (∑ σ' : OtherSig l.dirIdx, |M_m m σ'|) ≤ M_max := fun m hmk => by
            calc _ ≤ ∑ _σ' : OtherSig l.dirIdx, (lam + bias) := Finset.sum_le_sum fun σ' _ => hMLBd σ' m hmk
              _ = M_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hUp := metzler_2D_upper_doob_bound rFn e M_m δFn hMmaxNN he0 hM0 k.1
            hr0 hrSum1 (fun _ _ _ => le_max_right _ _) (fun _ _ _ => le_max_left _ _) hMBd
          have hSumRLe : (∑ j ∈ Finset.range k.1, ∑ d' : OtherDir l.dirIdx, rFn j d') ≤ R_tot := by
            have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            have hkMass : (k.1 : ℝ) ≤ certMass * (n : ℝ) :=
              le_trans (Nat.cast_le.mpr hkN) (Nat.floor_le (by unfold certMass; positivity))
            have hD0 := certBand1RateConst_pos.le
            calc _ ≤ ∑ _j ∈ Finset.range k.1, ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) :=
                  Finset.sum_le_sum fun j hj => hrSumJ j (Finset.mem_range.mp hj)
              _ = (k.1 : ℝ) * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (certMass * (n : ℝ)) * ((Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ))) :=
                  mul_le_mul_of_nonneg_right hkMass (by positivity)
              _ = R_tot := by dsimp only [R_tot]; field_simp [hnPos.ne']
          have hDriftLe : (∑ j ∈ Finset.range k.1, ∑ σ' : OtherSig l.dirIdx, δFn j σ') ≤ E_drift :=
            hDriftUpper k.1 hkN hkTc ω hkI hkLtTau hP
          have hSumELe : (∑ σ' : OtherSig l.dirIdx, e k.1 σ') ≤ B_tot := by
            dsimp only [B_tot]; nlinarith only [hUp, hSumRLe, hDriftLe, hMmaxNN]
          -- Multiply by `qSl` and match `((|A| / |C|) * (qRef / β))`!
          let qSl := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k.1 c
          have hQSlPos : 0 < qSl := Real.exp_pos _
          have hBandEq : c.band1Band l.dirIdx = Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ) := by
            rcases hANE with ⟨u₀, hu₀⟩
            exact paperRefinedCellPts_band_eq_on_line hn R0 M_dir l c
              (Finset.mem_inter.mp hu₀).1 (Finset.mem_inter.mp hu₀).2
          have hSumFr : (∑ σ' : OtherSig l.dirIdx,
              frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' k.1 ω) =
              (((ω ⟨k.1, Nat.lt_succ_of_le hkN⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ) / qSl := by
            have hEach : ∀ σ' : OtherSig l.dirIdx,
                frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' k.1 ω =
                  ((otherStateLabeledOpenSet (ω ⟨k.1, Nat.lt_succ_of_le hkN⟩) A l.dirIdx σ').card : ℝ) / qSl := fun σ' =>
              frozenOtherOpen_eq_of_lt _ _ _ _ _ _ _ _ _ _ _ ω k.1 hkN hkLtTau
            simp_rw [hEach, ← Finset.sum_div, sum_otherStateLabeledOpenSet_card]
            have hCellEq : spec.cellPts c = paperRefinedCellPts hn R0 M_dir c := rfl
            have hLineEq : spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept := rfl
            have hSetEq : (ω ⟨k.1, Nat.lt_succ_of_le hkN⟩).openSet ∩ A =
                (ω ⟨k.1, Nat.lt_succ_of_le hkN⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l := by
              rw [hCellEq, hLineEq]; ext u; simp only [A, Finset.mem_inter]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩
            rw [hSetEq]
          let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
          let β : ℝ := band1BetaTotStep M_dir n k.1 l.dir b
          have hβPos : 0 < β := betaTotOf_band1ParamOfLoad_pos _
          have hSumRef : (∑ σ' : OtherSig l.dirIdx, (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n k.1 c σ') * qSl =
              ((A.card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
                (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c / β) := by
            rw [← Finset.mul_sum]
            have hProd := sum_otherBand1SigProbStep_mul_beta_eq l.dirIdx M_dir n k.1 c
            rw [hBandEq] at hProd
            have hCellPos : (0 : ℝ) < ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero hCellNE)
            have hProdGen : (∏ d : PaperBand1DirIdx R0,
                  band1BetaTotStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                    (certStageOfStep n) M_dir n k.1 d.1 (c.band1Band d)) =
                (∑ σ' : OtherSig l.dirIdx, otherBand1SigProbStep l.dirIdx M_dir n k.1 c σ') * β := hProd.symm
            have hQRefEq : concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c =
                ((paperRefinedCellPts hn R0 M_dir c).card : ℝ) *
                  ((∑ σ' : OtherSig l.dirIdx, otherBand1SigProbStep l.dirIdx M_dir n k.1 c σ') * β) * qSl := by
              unfold concreteQRef concreteQRefGen concreteQHatGen
              rw [hProdGen]; dsimp only [qSl]; ring
            rw [hQRefEq]
            have hAlg : ∀ a c_card s_sum βv qv : ℝ, c_card ≠ 0 → βv ≠ 0 →
                (a * s_sum) * qv = (a / c_card) * ((c_card * (s_sum * βv) * qv) / βv) := by
              intro a c_card s_sum βv qv hc hβ; field_simp [hc, hβ]
            exact hAlg (A.card : ℝ) ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)
              (∑ σ' : OtherSig l.dirIdx, otherBand1SigProbStep l.dirIdx M_dir n k.1 c σ') β qSl
              hCellPos.ne' hβPos.ne'
          have hSumEExpand : (∑ σ' : OtherSig l.dirIdx, e k.1 σ') =
              (((ω ⟨k.1, Nat.lt_succ_of_le hkN⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ) / qSl -
              (∑ σ' : OtherSig l.dirIdx, (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n k.1 c σ') := by
            dsimp only [e]; rw [Finset.sum_sub_distrib, hSumFr]
          rw [hSumEExpand] at hSumELe
          have hCardLe : (((ω ⟨k.1, Nat.lt_succ_of_le hkN⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ) ≤
              ((A.card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
                (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c / β) + qSl * B_tot := by
            have hMul := mul_le_mul_of_nonneg_left hSumELe hQSlPos.le
            have hLhsEq : qSl * ((((ω ⟨k.1, Nat.lt_succ_of_le hkN⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ) / qSl -
                (∑ σ' : OtherSig l.dirIdx, (A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n k.1 c σ')) =
                (((ω ⟨k.1, Nat.lt_succ_of_le hkN⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ) -
                ((A.card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
                  (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c / β) := by
              rw [mul_sub, mul_div_cancel₀ _ hQSlPos.ne', mul_comm qSl _, hSumRef]
            rw [hLhsEq] at hMul; linarith only [hMul]
          have hAbsorb : qSl * B_tot ≤ certGloCoreRelTol *
              (((A.card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
                (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c / β)) := hBarrierAbsorb k.1 k.2 hkTc
          have hCellEq' : spec.cellPts c = paperRefinedCellPts hn R0 M_dir c := rfl
          have hLineEq' : spec.linePts l = latticeLinePts l.dir l.toLatticeIntercept := rfl
          have hACardEq : ((spec.cellPts c ∩ spec.linePts l).card : ℝ) = (A.card : ℝ) := by
            rw [hCellEq', hLineEq', Finset.inter_comm]
          rw [hACardEq, hCellEq'] at hStrict
          rw [hCellEq'] at hCardLe
          have hBetaEq : band1BetaTotStep M_dir n k.1 l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)) = β := rfl
          rw [hBetaEq] at hStrict
          have hDist : (1 + certGloCoreRelTol) * ((A.card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
              (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c / β) =
              ((A.card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
                (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c / β) +
              certGloCoreRelTol *
                (((A.card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
                  (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c / β)) := by ring
          linarith only [hCardLe, hAbsorb, hStrict, hDist])
      · exact hP.le
      · exact le_rfl
    · have h0 : μ.prob ω = 0 := le_antisymm (not_lt.mp hP) (μ.prob_nonneg ω); simp [h0]
  have hU1 := μ.probOf_or_le
    (fun ω => ∃ σ' : OtherSig l.dirIdx, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ Mt σ' k ω)
    (fun ω => (∃ σ' : OtherSig l.dirIdx, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ MtNeg σ' k ω) ∨
      (∃ σ' : OtherSig l.dirIdx, ∃ j < N, j < I_comb ω ∧
        observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j ω))
  have hU2 := μ.probOf_or_le
    (fun ω => ∃ σ' : OtherSig l.dirIdx, ∃ k ≤ N, k ≤ I_comb ω ∧ lam ≤ MtNeg σ' k ω)
    (fun ω => ∃ σ' : OtherSig l.dirIdx, ∃ j < N, j < I_comb ω ∧
      observableOtherBad (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A σ' B_norm j ω)
  linarith only [hCombine, hU1, hU2, hPosTail, hNegTail, hBadUnion]

/-- Bundled per-`(l, c)` parameter validity package for substantial Band-1 line-cell Freedman + Metzler tracking. -/
def Band1LineSubstParamsValid {n R0 M_dir RB2 : ℕ} (hn : 0 < n) (C0 uMax eta1 : ℝ)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    (L_ch R_F : ℝ) : Prop :=
  ∀ (l : PaperBand1LineIdx n R0) (c : PaperRefinedCell R0),
    c ∈ paperRefinedCellFinset R0 M_dir → paperRefinedCellIsLive R0 c →
    isBand1SubstCell hn R0 M_dir l c →
    (paperRefinedCellPts hn R0 M_dir c).card ≠ 0 ∧
    ∃ (B_geom M_v M_t B_raw B_scale qSl_min A_max B3_rate U_open V_max lam E_drift : ℝ),
      0 < B_raw ∧ 0 ≤ B_scale ∧ 0 < qSl_min ∧ 0 ≤ B3_rate ∧ 0 ≤ U_open ∧ 0 < V_max ∧ 0 < lam ∧
      (∀ j < Nat.floor (certMass * (n : ℝ)), j + 1 ≤ paperRefinedCellExitTick n R0 c →
        qSl_min ≤ concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ∧
      (R_F * (2 * (V_max + 2 * (B_raw / qSl_min + B_scale) * lam / 3)) ≤ lam ^ 2) ∧
      (B_geom + (Fintype.card (OtherDir l.dirIdx) : ℝ) + (2 * M_v + L_ch) + (2 * M_t + L_ch) ≤ B_raw) ∧
      (((latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c).card : ℝ) ≤ A_max) ∧
      (((otherBand1LinesMeeting l.dirIdx (latticeLinePts l.dir l.toLatticeIntercept ∩
          paperRefinedCellPts hn R0 M_dir c)).card : ℝ) * (certBand1RateConst / (n : ℝ)) ≤ M_v) ∧
      (let N := Nat.floor (certMass * (n : ℝ))
       let B_norm : ℝ := B_raw / qSl_min + B_scale
       let stepRate : ℝ :=
         (Fintype.card (PaperBand1DirIdx R0) : ℝ) * (certBand1RateConst / (n : ℝ)) +
         (20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ)) + B3_rate
       (N : ℝ) * (B_norm * (2 * U_open * stepRate + B_scale)) ≤ V_max) ∧
      (∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))), j ≤ paperRefinedCellExitTick n R0 c →
        ∀ ω, j < prefixStop rStop ω →
          let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
          let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
          let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
          st.aborted = false ∧
          (∀ c' ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c').card ≠ 0) ∧
          (∀ c' ∈ spec.A_cur j, ∀ w ∈ st.openSet ∩ spec.cellPts c',
            w ∉ latticeLinePts l.dir l.toLatticeIntercept ∨ st.lineState l = 0 →
            (((st.openSet ∩ A) ∩ geometricBlocked st.placed w).card : ℝ) ≤ B_geom) ∧
          (((st.openSet ∩ A).card : ℝ) *
            ((20 * C0 * uMax * eta1 + certAlphaDiscDerivMax) * (Real.log (n : ℝ) / (n : ℝ))) ≤ M_t) ∧
          (((st.openSet ∩ A).card : ℝ) ≤
            U_open * concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c) ∧
          (∀ σ' : OtherSig l.dirIdx,
            |1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 (j + 1) c -
             1 / concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
                certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 j c| *
              ((otherStateLabeledOpenSet st A l.dirIdx σ').card : ℝ) ≤ B_scale) ∧
          (∀ u ∈ st.openSet ∩ A,
            band2DelProb spec j st u ≤ spec.hLowMax j ∧
            (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
            band3DelProb spec j st u ≤ B3_rate) ∧
          (∀ l' : PaperBand1LineIdx n R0, (st.lineState l').1 < 2 →
            realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') ≤
              spec.targetRate j l' ∧
            spec.targetRate j l' ≤ 1 ∧
            realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l') < 1)) ∧
      (∀ (k : ℕ), k ≤ Nat.floor (certMass * (n : ℝ)) → k ≤ paperRefinedCellExitTick n R0 c →
        ∀ ω, k ≤ prefixStop rStop ω → k < prefixStop (band1LineClosedRule (N := Nat.floor (certMass * (n : ℝ))) l) ω →
          0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1))
            (initFullState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ)))).prob ω →
          let N := Nat.floor (certMass * (n : ℝ))
          let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
          let rCO : ℕ → OtherDir l.dirIdx → ℝ := fun j d' => band1BlockTargetRate M_dir n j d'.1.1 (c.band1Band d'.1)
          let e := fun m τ' =>
            frozenOtherOpen (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω -
              ((A.card : ℝ) * otherBand1SigProbStep l.dirIdx M_dir n m c τ')
          let M_m := fun m τ' => frozenOtherDoob (N := N) hn R0 M_dir RB2 C0 uMax eta1 l c A τ' m ω
          (∑ j ∈ Finset.range k, ∑ σ' : OtherSig l.dirIdx,
            max (((e (j + 1) σ' - M_m (j + 1) σ') - (e j σ' - M_m j σ')) -
              (metzlerOp (rCO j) (e j) σ' - e j σ')) 0) ≤ E_drift) ∧
      (∀ (k : ℕ), k < Nat.floor (certMass * (n : ℝ)) → k ≤ paperRefinedCellExitTick n R0 c →
        let N := Nat.floor (certMass * (n : ℝ))
        let p_bad : ℝ := 2 * Real.exp (-L_ch)
        let R_tot : ℝ := certMass * (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst
        let bias : ℝ := (N : ℝ) * (A_max / qSl_min + B_scale) * p_bad
        let M_max : ℝ := (Fintype.card (OtherSig l.dirIdx) : ℝ) * (lam + bias)
        let B_tot : ℝ := (1 + 2 * R_tot) * M_max + E_drift
        let A := latticeLinePts l.dir l.toLatticeIntercept ∩ paperRefinedCellPts hn R0 M_dir c
        let b : ℤ := Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)
        let β : ℝ := band1BetaTotStep M_dir n k l.dir b
        concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) hn R0 M_dir RB2 C0 uMax eta1 k c * B_tot ≤
          certGloCoreRelTol *
            (((A.card : ℝ) / ((paperRefinedCellPts hn R0 M_dir c).card : ℝ)) *
              (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k c / β)))

/-- **COMPLETE FIRST-FAILURE TAIL FOR `ruleGloBand1LineOpenTrack` (`concretePaperSpecFull_band1LineOpenTrack_firstFailure_tail`)**:
    Combines corner-grazing Band-1 line-cell packing (`concretePaperSpecFull_band1LineCornerGrazing_tail`) and
    substantial Band-1 line-cell `(D - 1)`-direction frozen Metzler-Doob tracking
    (`concretePaperSpecFull_band1LineSubst_single_tail`) to discharge `ruleGloBand1LineOpenTrack` completely! -/
theorem concretePaperSpecFull_band1LineOpenTrack_firstFailure_tail
    {n R0 M_dir RB2 : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir) (hR0RB2 : R0 ≤ RB2)
    {C0 uMax eta1 : ℝ} (hC0 : 0 ≤ C0) (huMax : 0 ≤ uMax) (heta1 : 0 ≤ eta1)
    (hDirCap : ∀ d : ℤ × ℤ, IsPrimitiveVec d → ∀ x y : ℝ, lambdaLine rhoTildeM400Tree d x y < 2 - certEpsDir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hnDir : (Fintype.card (PaperBand1DirIdx R0) : ℝ) * certBand1RateConst ≤ (n : ℝ))
    (hBand2Sharp : 20 * C0 * uMax * eta1 * certMass ≤ (1 / 100000 : ℝ) * certEps0)
    (rStop : FailureRule (FullProcessState n (PaperBand1LineIdx n R0)) (Nat.floor (certMass * (n : ℝ))))
    {c_cell c_qRef Q_min p_col_max M_4cyc E_b3 L_ch R_F : ℝ}
    (hcCell : 0 < c_cell) (hcRef : 0 < c_qRef) (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (hM40 : 0 ≤ M_4cyc) (hExpEB3 : Real.exp E_b3 ≤ 3)
    (hPairCap1 : (Nat.floor (certMass * (n : ℝ)) : ℝ) *
      (((extMomentOrder n : ℝ) ^ 2) * (p_col_max + (2 + M_4cyc) / Q_min)) ≤ 1)
    (hCalB1Graz :
      16 * (extMomentOrder n : ℝ) ≤
        ((25 / 100000 : ℝ) * certEpsDir * c_qRef) * ((n : ℝ) ^ ((96 / 100 : ℝ) * certEps0)) ∧
      48 * ((n : ℝ) ^ (-(9999 / 100000 : ℝ) * certEps0)) ≤ (25 / 100000 : ℝ) * certEpsDir * c_cell)
    (hQCellAll : ∀ k < Nat.floor (certMass * (n : ℝ)),
      ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur k,
        c_cell * ((n : ℝ) ^ 2) *
          concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c ≤
          concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c ∧
        c_qRef * ((n : ℝ) ^ (1 + (96 / 100 : ℝ) * certEps0)) ≤
          concreteQRef (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 k c)
    (hGoodStep : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ))),
      ∀ ω, j < prefixStop rStop ω →
        let hn : 0 < n := by omega
        let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        st.aborted = false ∧
        (∀ c ∈ spec.A_cur j, Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ)) ∧
        (∀ v, spec.hLowMax j + spec.pSub j v ≤ 1) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          RB2 < rInfVec (primVec ((v.1 : ℤ) - (u.1 : ℤ), (v.2 : ℤ) - (u.2 : ℤ))) →
          realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            (st.openSet ∩ primLinePts u v) ≤ p_col_max) ∧
        (∀ u ∈ st.openSet, ∀ v ∈ st.openSet, u ≠ v →
          ((fourCycleMidpoints RB2 st.placed st.openSet u v).card : ℝ) ≤ M_4cyc))
    (h_lo : ℕ → (Fin n × Fin n) → ℝ)
    (hh0 : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ v, 0 ≤ h_lo j v)
    (hhMax : ∀ j < Nat.floor (certMass * (n : ℝ)), ∀ v,
      h_lo j v ≤ certAlphaDiscDerivMax * (Real.log (n : ℝ) / (n : ℝ)))
    (hHazB3 : ∀ (j : ℕ) (hj : j < Nat.floor (certMass * (n : ℝ)))
      (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n R0)),
      j < prefixStop rStop ω →
      let hn : 0 < n := by omega
      let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      ∀ v ∈ st.openSet, h_lo j v ≤ band3DelProb spec j st v + pSubLive spec j v)
    (hCancel : ∀ (j : ℕ) (_hj : j < Nat.floor (certMass * (n : ℝ)))
      (c : PaperRefinedCell R0),
      c ∈ (concretePaperSpecFull (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1).A_cur j →
      ∀ v ∈ paperRefinedCellPts (by omega : 0 < n) R0 M_dir c,
        Real.exp (-(∑ i ∈ Finset.range j, h_lo i v)) ≤
          Real.exp E_b3 *
            Real.exp (20 * C0 * uMax * eta1 * ((j : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) *
            concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
              certStageMass (certStageOfStep n) (by omega : 0 < n) R0 M_dir RB2 C0 uMax eta1 j c)
    (hSubstParams : Band1LineSubstParamsValid (by omega : 0 < n) (R0 := R0) (M_dir := M_dir) (RB2 := RB2)
      C0 uMax eta1 rStop L_ch R_F) :
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn R0 M_dir RB2 C0 uMax eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n R0)) N
    let s := extMomentOrder n
    let p_bad : ℝ := 2 * Real.exp (-L_ch)
    μ.probOf (fun ω => prefixStop (ruleGloBand1LineOpenTrack hn R0 M_dir RB2 C0 uMax eta1) ω ≤ N ∧
        prefixStop (ruleGloBand1LineOpenTrack hn R0 M_dir RB2 C0 uMax eta1) ω ≤ prefixStop rStop ω) ≤
      ((N : ℝ) * (Fintype.card (PaperBand1LineIdx n R0) : ℝ) *
        ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) +
      ((Fintype.card (PaperBand1LineIdx n R0) : ℝ) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
        (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
         (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad)) := by
  intro hn N spec μ s p_bad
  let EvGraz : (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop := fun ω =>
    ∃ k : Fin N, k.1 ≤ prefixStop rStop ω ∧ ∃ l : PaperBand1LineIdx n R0, ∃ c ∈ spec.A_cur k.1,
      ¬ isBand1SubstCell hn R0 M_dir l c ∧
      ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 c <
        (((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts c ∩ spec.linePts l).card : ℝ)
  let Idx := PaperBand1LineIdx n R0 × {c : PaperRefinedCell R0 // c ∈ paperRefinedCellFinset R0 M_dir}
  let EvSubst : Idx → (Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n R0)) → Prop := fun p ω =>
    paperRefinedCellIsLive R0 p.2.1 ∧ isBand1SubstCell hn R0 M_dir p.1 p.2.1 ∧
    ∃ k : Fin N, k.1 ≤ paperRefinedCellExitTick n R0 p.2.1 ∧ k.1 ≤ prefixStop rStop ω ∧
      ((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).lineState p.1).1 < 2 ∧
      let b : ℤ := Int.ediv (p.1.paperIntercept * (M_dir : ℤ)) (n : ℤ)
      let β : ℝ := band1BetaTotStep M_dir n k.1 p.1.dir b
      let qRef := concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k.1 p.2.1
      (1 + certGloCoreRelTol) *
          (((spec.cellPts p.2.1 ∩ spec.linePts p.1).card : ℝ) / ((spec.cellPts p.2.1).card : ℝ)) *
          (qRef / β) <
        (((ω ⟨k.1, Nat.lt_succ_of_le k.2.le⟩).openSet ∩ spec.cellPts p.2.1 ∩ spec.linePts p.1).card : ℝ)
  have hSubSplit : μ.probOf (fun ω => prefixStop (ruleGloBand1LineOpenTrack hn R0 M_dir RB2 C0 uMax eta1) ω ≤ N ∧
        prefixStop (ruleGloBand1LineOpenTrack hn R0 M_dir RB2 C0 uMax eta1) ω ≤ prefixStop rStop ω) ≤
      μ.probOf (fun ω => EvGraz ω ∨ ∃ p : Idx, EvSubst p ω) := by
    refine μ.probOf_mono ?_
    rintro ω ⟨hLeN, hLeStop⟩
    let k0 := prefixStop (ruleGloBand1LineOpenTrack hn R0 M_dir RB2 C0 uMax eta1) ω
    have hF : ruleGloBand1LineOpenTrack hn R0 M_dir RB2 C0 uMax eta1 ⟨k0, Nat.lt_succ_of_le hLeN⟩
        (pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩) :=
      ((firstFailure_eq_iff (fun j => ruleGloBand1LineOpenTrack hn R0 M_dir RB2 C0 uMax eta1 j (pathPrefix ω j))
        ⟨k0, Nat.lt_succ_of_le hLeN⟩).mp rfl).1
    have hPt : pathPrefix ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ (Fin.last k0) = ω ⟨k0, Nat.lt_succ_of_le hLeN⟩ := by
      unfold pathPrefix; congr 1
    unfold ruleGloBand1LineOpenTrack at hF
    rw [hPt] at hF
    rcases hF with ⟨hk0Lt, l, hlOpen, c, hcAct, hGt⟩
    have hcProp := paperRefinedCell_active_properties hk0Lt hcAct
    have hQ0 : 0 ≤ concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k0 c := by
      unfold concreteQRef concreteQRefGen concreteQHatGen concreteQSlHatGen
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ => (betaTotOf_band1ParamOfLoad_pos _).le) (Real.exp_pos _).le)
    have hEps0 : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
    have hTol0 := certGloCoreRelTol_pos.le
    have hβ0 : 0 < band1BetaTotStep M_dir n k0 l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ)) :=
      betaTotOf_band1ParamOfLoad_pos _
    by_cases hSub : isBand1SubstCell hn R0 M_dir l c
    · right
      refine ⟨(l, ⟨c, hcProp.1⟩), hcProp.2.2.1, hSub, ⟨k0, hk0Lt⟩, hcProp.2.2.2, hLeStop, hlOpen, ?_⟩
      have hGrzNN : 0 ≤ ((5 / 10000 : ℝ) * certEpsDir / (n : ℝ)) * concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k0 c := by positivity
      linarith only [hGt, hGrzNN]
    · left
      refine ⟨⟨k0, hk0Lt⟩, hLeStop, l, c, hcAct, hSub, ?_⟩
      have hMainNN : 0 ≤ (1 + certGloCoreRelTol) *
          (((spec.cellPts c ∩ spec.linePts l).card : ℝ) / ((spec.cellPts c).card : ℝ)) *
          (concreteQRef hn R0 M_dir RB2 C0 uMax eta1 k0 c /
            band1BetaTotStep M_dir n k0 l.dir (Int.ediv (l.paperIntercept * (M_dir : ℤ)) (n : ℤ))) := by positivity
      linarith only [hGt, hMainNN]
  have hGrazTail : μ.probOf EvGraz ≤
      ((N : ℝ) * (Fintype.card (PaperBand1LineIdx n R0) : ℝ) *
        ((paperRefinedCellFinset R0 M_dir).card : ℝ) * Real.exp 1) * ((1 / 4 : ℝ) ^ s) :=
    concretePaperSpecFull_band1LineCornerGrazing_tail hn3 R0 M_dir RB2 hR0RB2
      C0 uMax eta1 hC0 huMax heta1 hBand2Sharp rStop hcCell hcRef hQPos hColNN hM40 hExpEB3
      hPairCap1 hCalB1Graz hQCellAll hGoodStep h_lo hh0 hhMax hHazB3 hCancel
  have hSubstPerP : ∀ p : Idx, μ.probOf (EvSubst p) ≤
      2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
      (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) := fun ⟨l, ⟨c, hcMem⟩⟩ => by
    by_cases hCond : paperRefinedCellIsLive R0 c ∧ isBand1SubstCell hn R0 M_dir l c
    · rcases hSubstParams l c hcMem hCond.1 hCond.2 with
        ⟨hCellNE, B_geom, M_v, M_t, B_raw, B_scale, qSl_min, A_max, B3_rate, U_open, V_max, lam, E_drift,
         hBrawPos, hBsc0, hqSlPos, hB30, hU0, hVpos, hLamPos, hQSlLo, hRatio, hBrawGe, hACard, hMv,
         hVarBudget, hGoodState, hDriftUpper, hBarrierAbsorb⟩
      have hSingle := concretePaperSpecFull_band1LineSubst_single_tail hn3 hM hDiv80k hC0 huMax heta1
        hDirCap hMSize hnSize hnDir rStop l c hCond.1 hCellNE hBrawPos hBsc0 hqSlPos hB30 hU0 hVpos hLamPos
        hQSlLo hRatio hBrawGe hACard hMv hVarBudget hGoodState hDriftUpper hBarrierAbsorb
      have hCardLe : (Fintype.card (OtherSig l.dirIdx) : ℝ) ≤ (Fintype.card (Band1StateSig R0) : ℝ) := by
        have hInj : Function.Injective (extSig l.dirIdx false) := fun σ₁ σ₂ h =>
          funext fun d' => by have := congrFun h d'.1; rwa [extSig_other, extSig_other] at this
        exact_mod_cast Fintype.card_le_of_injective _ hInj
      have hStep1 : μ.probOf (EvSubst (l, ⟨c, hcMem⟩)) ≤
          2 * (Fintype.card (OtherSig l.dirIdx) : ℝ) * Real.exp (-R_F) +
          (Fintype.card (OtherSig l.dirIdx) : ℝ) * ((N : ℝ) * p_bad) :=
        le_trans (μ.probOf_mono fun _ h => h.2.2) hSingle
      have h1 : 2 * (Fintype.card (OtherSig l.dirIdx) : ℝ) * Real.exp (-R_F) ≤
          2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardLe (by norm_num)) (Real.exp_pos _).le
      have h2 : (Fintype.card (OtherSig l.dirIdx) : ℝ) * ((N : ℝ) * p_bad) ≤
          (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad) :=
        mul_le_mul_of_nonneg_right hCardLe (by dsimp only [p_bad]; positivity)
      linarith only [hStep1, h1, h2]
    · have h0 : μ.probOf (EvSubst (l, ⟨c, hcMem⟩)) = 0 := by
        unfold FinProbSpace.probOf
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with h
        · exact absurd ⟨h.1, h.2.1⟩ hCond
        · rfl
      rw [h0]; dsimp only [p_bad]; positivity
  have hSubstUnion : μ.probOf (fun ω => ∃ p : Idx, EvSubst p ω) ≤
      ((Fintype.card (PaperBand1LineIdx n R0) : ℝ) * ((paperRefinedCellFinset R0 M_dir).card : ℝ)) *
        (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
         (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad)) := by
    calc _ ≤ ∑ p : Idx, μ.probOf (EvSubst p) := μ.probOf_exists_univ_le _
      _ ≤ ∑ _p : Idx, (2 * (Fintype.card (Band1StateSig R0) : ℝ) * Real.exp (-R_F) +
            (Fintype.card (Band1StateSig R0) : ℝ) * ((N : ℝ) * p_bad)) := Finset.sum_le_sum fun p _ => hSubstPerP p
      _ = (Fintype.card Idx : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by dsimp only [Idx]; simp only [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  have hOr := μ.probOf_or_le EvGraz (fun ω => ∃ p : Idx, EvSubst p ω)
  linarith only [hSubSplit, hOr, hGrazTail, hSubstUnion]

end NoThreeInLine.Closure
