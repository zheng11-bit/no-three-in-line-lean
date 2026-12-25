import Mathlib.Tactic.FinCases
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Closure.ConcreteStkDevWindows

namespace NoThreeInLine.Closure

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

attribute [local implicit_reducible] StkResIdx.pathLen

lemma stkResTailPFac_nonneg {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro D₀ M_stk : ℕ}
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hLen : 1 ≤ r.len.1) (k : ℕ) :
    0 ≤ stkResTailPFac hn M_dir RB2 r hLen k := by
  unfold stkResTailPFac
  have hSig0 : ∀ (c : PaperRefinedCell certScheduleBaseActual.R0) (σ : Band1StateSig certScheduleBaseActual.R0), 0 ≤ band1SigProbStep M_dir n k c σ := fun c σ => by
    unfold band1SigProbStep band1SigProbStepGen; refine Finset.prod_nonneg fun d _ => ?_
    split_ifs
    · unfold band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    · unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le
  have hQ0 : ∀ c, 0 ≤ concreteQSlCell hn M_dir RB2 k c := fun _ => (Real.exp_pos _).le
  refine mul_nonneg ?_ (mul_nonneg (hSig0 _ _) (hQ0 _))
  split_ifs
  · exact div_nonneg (concreteRhoCell_nonneg k _) (Nat.cast_nonneg _)
  · exact mul_nonneg (hSig0 _ _) (hQ0 _)

private lemma stkTail_slots {R0 M m D : ℕ} (T : Band3PathTemplateRes R0 M m D 1) :
    T.nonRootPlacedSlots = (if T.midPlaced 0 then {1} else ∅ : Finset (Fin 3)) ∧
    T.nonRootOpenSlots = (if T.midPlaced 0 then {2} else {1,2} : Finset (Fin 3)) := by
  have hm : T.isPlaced (1 : Fin 3) = T.midPlaced 0 := T.isPlaced_midSlot (0 : Fin 1)
  have he : T.isPlaced (2 : Fin 3) = false := T.isPlaced_spineSlot (Fin.last 1)
  cases h : T.midPlaced 0 <;> constructor <;> ext i <;> fin_cases i <;>
    simp [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.nonRootOpenSlots,
      Band3PathTemplateRes.placedSlots, Band3PathTemplateRes.openSlots, hm, he, h]

/-- Exact identity `stkResVRef (stkResTail1 r hLen y) k = |G(U(y))| * stkResTailPFac r hLen k`! -/
lemma stkResVRef_tail1_eq {n : ℕ} (hn : 0 < n) (M_dir RB2 : ℕ)
    {m_micro : ℕ} (hm : 0 < m_micro) (D₀ M_stk : ℕ)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M_stk)
    (hLen : 1 ≤ r.len.1) (y : Fin n × Fin n) (k : ℕ) :
    stkResVRef hn M_dir RB2 hm D₀ M_stk (stkResTail1 r hLen y) k =
      ((stkGeoRealizationsRes hn certScheduleBaseActual.R0 M_dir RB2 hm D₀ M_stk (stkResTail1 r hLen y)).card : ℝ) *
        stkResTailPFac hn M_dir RB2 r hLen k := by
  let U := stkResTail1 r hLen y
  let T : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ 1 := U.template
  have hT : T.midPlaced 0 = r.template.midPlaced ⟨r.len.1, by omega⟩ := rfl
  obtain ⟨hP,hO⟩ := stkTail_slots T
  rw [hT] at hP hO
  dsimp only [T,U] at hP hO
  unfold stkResVRef
  erw [hP, hO]
  dsimp only [stkResTailPFac]
  cases h : r.template.midPlaced ⟨r.len.1, by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.prod_empty, mul_one, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    rfl
  · simp only [↓reduceIte]
    rw [Finset.prod_singleton, Finset.prod_singleton, mul_assoc]
    rfl

set_option maxHeartbeats 1600000 in
/-- Uniform weight bound `stkResVRef (stkResTail1 r hLen y) k ≤ 24 * n² * ln n * stkResTailPFac r hLen k`
    and exact prefix-to-full scale product inequality
    `(24 * n² * ln n * stkResTailPFac r hLen k) * stkResVScaleFull r⁻ k ≤ (24^p.Mstk + 24) * stkResVScaleFull r k`! -/
lemma stkRes_tailPFac_mul_prefix_vScaleFull_le {n M_dir RB2 m_micro D₀ : ℕ}
    (hn3 : 3 ≤ n) (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2) (hRB2 : 1 ≤ RB2) (hm : 0 < m_micro)
    (r : StkResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ certScheduleBaseActual.Mstk)
    (hLen : 1 ≤ r.len.1) (k : ℕ) :
    let hn : 0 < n := by omega
    let p := certScheduleBaseActual
    let r_pre := stkResPrefix r hLen
    let W_max : ℝ := 24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * stkResTailPFac hn M_dir RB2 r hLen k
    (∀ y : Fin n × Fin n, stkResVRef hn M_dir RB2 hm D₀ p.Mstk (stkResTail1 r hLen y) k ≤ W_max) ∧
    W_max * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r_pre k ≤
      ((24 : ℝ) ^ p.Mstk + 24) * stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r k := by
  intro hn p r_pre W_max
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hTF0 : 0 ≤ stkResTailPFac hn M_dir RB2 r hLen k := stkResTailPFac_nonneg hn M_dir RB2 r hLen k
  constructor
  · intro y; rw [stkResVRef_tail1_eq]
    have hC := card_stkGeoRealizationsRes_le_stk hn3 hRB2 hR0RB2 hm (stkResTail1 r hLen y)
    simp only [stkResTail1, StkResIdx.pathLen, zero_add, pow_one] at hC
    exact mul_le_mul_of_nonneg_right hC hTF0
  · -- Geometric factor: `(24 * n² * ln n) * (|G(r⁻)| + G_env(r⁻)) ≤ (24^p.Mstk + 24) * (|G(r)| + G_env(r))`!
    have hGeoMul : (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) *
        (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre) ≤
        ((24 : ℝ) ^ p.Mstk + 24) *
        (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) := by
      have hC_pre := card_stkGeoRealizationsRes_le_depth1_mul hn3 hRB2 hR0RB2 hm r_pre
      have hD1Eq : stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre =
          stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r := rfl
      have hLenEq : r_pre.len.1 + 1 = r.len.1 := by dsimp [r_pre, stkResPrefix]; omega
      have hFlEq : stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r_pre * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
          stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r := by
        unfold stkResGeoFloor StkResIdx.pathLen
        have hSub : r.len.1 = r_pre.len.1 + 1 := by change r.len.1 = r.len.1 - 1 + 1; omega
        by_cases hP : (r.template.region ⟨1, by omega⟩).1.isRight ∨ (r.template.region ⟨2, by omega⟩).1.isRight
        · rw [if_pos (show (r_pre.template.region ⟨1, by omega⟩).1.isRight ∨ (r_pre.template.region ⟨2, by omega⟩).1.isRight from hP),
              if_pos hP, hSub, pow_succ]; ring
        · rw [if_neg (show ¬ ((r_pre.template.region ⟨1, by omega⟩).1.isRight ∨ (r_pre.template.region ⟨2, by omega⟩).1.isRight) from hP),
              if_neg hP, hSub, pow_succ]; ring
      have hEnv_preLe : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
        unfold stkResGeoEnv
        rw [if_neg (by omega : r.len.1 ≠ 0), add_mul, hFlEq]
        refine add_le_add ?_ le_rfl
        split_ifs
        · rw [zero_mul]; unfold stkResDepth1Geo; positivity
        · rw [hD1Eq, mul_assoc, ← pow_succ, hLenEq]
      have hPow24 : (24 : ℝ) ^ r.len.1 ≤ (24 : ℝ) ^ p.Mstk := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt r.len.2)
      have hC_preMul : (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).card : ℝ) ≤
          (24 : ℝ) ^ p.Mstk * (stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1) := by
        calc _ ≤ (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              (stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r_pre.len.1) :=
              mul_le_mul_of_nonneg_left (hD1Eq ▸ hC_pre) (by positivity)
          _ = stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * (24 * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) ^ (r_pre.len.1 + 1) := by
              rw [pow_succ]; ring
          _ = (24 : ℝ) ^ r.len.1 * (stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1) := by
              rw [hLenEq, mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hPow24 (by unfold stkResDepth1Geo; positivity)
      have hD1LeEnv : stkResDepth1Geo hn p.R0 M_dir RB2 hm D₀ p.Mstk r * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ r.len.1 ≤
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
        unfold stkResGeoEnv; rw [if_neg (by omega : r.len.1 ≠ 0)]
        have hFl0 : 0 ≤ stkResGeoFloor p.R0 M_dir m_micro D₀ p.Mstk r := by
          unfold stkResGeoFloor; split_ifs
          · unfold egloScaleB; positivity
          · positivity
        linarith
      have hEnvLeTot : stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r ≤
          ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := le_add_of_nonneg_left (Nat.cast_nonneg _)
      have h24Env : (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre ≤
          24 * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by
        have hEq : (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre =
            24 * (stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre * ((n : ℝ) ^ 2 * Real.log (n : ℝ))) := by ring
        rw [hEq]; exact mul_le_mul_of_nonneg_left hEnv_preLe (by norm_num)
      calc _ = (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * ((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).card : ℝ) +
              (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre := by ring
        _ ≤ (24 : ℝ) ^ p.Mstk * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r +
              24 * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r :=
            add_le_add (le_trans hC_preMul (mul_le_mul_of_nonneg_left hD1LeEnv (by positivity))) h24Env
        _ = ((24 : ℝ) ^ p.Mstk + 24) * stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hEnvLeTot (by positivity)
    -- Time-dependent slot factors: `stkResTailPFac ≤ tail_full_factor` (dropping `β₀ ≤ 1`)!
    have hSigLe : ∀ (c : PaperRefinedCell p.R0) (σ : Band1StateSig p.R0),
        band1SigProbStep M_dir n k c σ ≤
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true), concreteBeta1Cell M_dir n k c d := fun c σ => by
      unfold band1SigProbStep band1SigProbStepGen concreteBeta1Cell
      have hPart : (Finset.univ : Finset (PaperBand1DirIdx p.R0)) =
          (Finset.univ.filter fun d => σ d = true) ∪ (Finset.univ.filter fun d => σ d = false) := by
        ext d; simp
      have hDisj : Disjoint (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ d = true)
          (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ d = false) :=
        Finset.disjoint_left.mpr fun d h1 h2 => by exact Bool.noConfusion ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_lhs => rw [hPart, Finset.prod_union hDisj]
      have hT : (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
            if σ d = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
            else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) =
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
            band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d) :=
        Finset.prod_congr rfl fun d hd => if_pos (Finset.mem_filter.mp hd).2
      have hF : (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
            if σ d = true then band1Beta1StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d)
            else band1Beta0StepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d)) ≤ 1 :=
        Finset.prod_le_one₀ (fun d hd => by rw [if_neg (by rw [(Finset.mem_filter.mp hd).2]; decide)]; unfold band1Beta0StepGen beta0Of; exact (Real.exp_pos _).le)
          (fun d hd => by rw [if_neg (by rw [(Finset.mem_filter.mp hd).2]; decide)]; unfold band1Beta0StepGen beta0Of; exact Real.exp_le_one_iff.mpr (by linarith [band1ParamOfLoad_nonneg (band1CumLoadStepGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) (certStageOfStep n) M_dir n k d.1 (c.band1Band d))]))
      rw [hT]; exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _) hF
    let embed : Fin (2 * (r_pre.len.1 + 1) + 1) → Fin (2 * (r.len.1 + 1) + 1) :=
      fun i => ⟨i.1, by have := i.2; dsimp [r_pre, stkResPrefix] at *; omega⟩
    have hEmbInj : Function.Injective embed := fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)
    let last_j : Fin r.pathLen := ⟨r.len.1, by unfold StkResIdx.pathLen; omega⟩
    let iMid : Fin (2 * (r.len.1 + 1) + 1) := ⟨2 * r.len.1 + 1, by omega⟩
    let iEnd : Fin (2 * (r.len.1 + 1) + 1) := ⟨2 * r.len.1 + 2, by omega⟩
    have hMid : r.template.isPlaced iMid = r.template.midPlaced last_j :=
      r.template.isPlaced_midSlot last_j
    have hNotEmbMid : iMid ∉ r_pre.template.nonRootPlacedSlots.image embed ∧ iMid ∉ r_pre.template.nonRootOpenSlots.image embed := by
      constructor <;> (intro h; rcases Finset.mem_image.mp h with ⟨x, _, hEq⟩; have := congrArg Fin.val hEq; have := x.2; dsimp [embed, iMid, r_pre, stkResPrefix] at *; omega)
    have hNotEmbEnd : iEnd ∉ r_pre.template.nonRootOpenSlots.image embed := by
      intro h; rcases Finset.mem_image.mp h with ⟨x, _, hEq⟩; have := congrArg Fin.val hEq; have := x.2; dsimp [embed, iEnd, r_pre, stkResPrefix] at *; omega
    have hSplitSlot :
        stkResTailPFac hn M_dir RB2 r hLen k *
          ((∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_pre.template.region i)) / (n : ℝ)) *
           (∏ i ∈ r_pre.template.nonRootOpenSlots,
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)) *
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r_pre.template.sig i d = true),
                concreteBeta1Cell M_dir n k (band3RegionResCell (r_pre.template.region i)) d)) ≤
        (∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
        (∏ i ∈ r.template.nonRootOpenSlots,
          concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) *
          ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d) := by
      have hEmbPl : ∀ i : Fin (2 * (r_pre.len.1 + 1) + 1), r_pre.template.isPlaced i = r.template.isPlaced (embed i) := fun i => by
        unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
        · dsimp [r_pre, stkResPrefix, embed]
        · rfl
      have hPlSub : r.template.nonRootPlacedSlots =
          if r.template.midPlaced last_j = true then insert iMid (r_pre.template.nonRootPlacedSlots.image embed)
          else r_pre.template.nonRootPlacedSlots.image embed := by
        ext x; simp only [Band3PathTemplateRes.nonRootPlacedSlots, Band3PathTemplateRes.placedSlots,
          Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hM
        · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hT, hx0⟩
            by_cases hLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
            · right; refine ⟨⟨x.1, hLt⟩, ⟨?_, hx0⟩, Fin.ext rfl⟩; rw [hEmbPl]; exact hT
            · left; unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
              · apply Fin.ext; have := x.2; dsimp [iMid, r_pre, stkResPrefix] at *; omega
          · rintro (rfl | ⟨y, ⟨hyT, hy0⟩, rfl⟩)
            · exact ⟨hMid.trans hM, by simp [iMid]⟩
            · exact ⟨by rw [← hEmbPl]; exact hyT, hy0⟩
        · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hT, hx0⟩
            have hLt : x.1 < 2 * (r_pre.len.1 + 1) + 1 := by
              by_contra hGe; unfold Band3PathTemplateRes.isPlaced at hT; split_ifs at hT with hOdd
              · have hxEq : x.1 / 2 = r.len.1 := by have := x.2; dsimp [r_pre, stkResPrefix] at hGe; omega
                have hMEq : r.template.midPlaced last_j = true := by convert hT using 2; exact Fin.ext hxEq.symm
                exact hM hMEq
            exact ⟨⟨x.1, hLt⟩, ⟨by rw [hEmbPl]; exact hT, hx0⟩, Fin.ext rfl⟩
          · rintro ⟨y, ⟨hyT, hy0⟩, rfl⟩; exact ⟨by rw [← hEmbPl]; exact hyT, hy0⟩
      have hOpSub : r.template.nonRootOpenSlots =
          if r.template.midPlaced last_j = true then insert iEnd (r_pre.template.nonRootOpenSlots.image embed)
          else insert iMid (insert iEnd (r_pre.template.nonRootOpenSlots.image embed)) := by
        ext x; simp only [Band3PathTemplateRes.nonRootOpenSlots, Band3PathTemplateRes.openSlots,
          Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hM
        · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hF, hx0⟩
            by_cases hLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
            · right; exact ⟨⟨x.1, hLt⟩, ⟨by rw [hEmbPl]; exact hF, hx0⟩, Fin.ext rfl⟩
            · left; apply Fin.ext; by_contra hNe
              have hxMid : x.1 = 2 * r.len.1 + 1 := by have := x.2; dsimp [iEnd, r_pre, stkResPrefix] at *; omega
              unfold Band3PathTemplateRes.isPlaced at hF; rw [dif_pos (by omega)] at hF
              have hEqJ : (⟨x.1 / 2, by omega⟩ : Fin (r.len.1 + 1)) = last_j := Fin.ext (by dsimp [last_j]; omega)
              rw [hEqJ, hM] at hF; cases hF
          · rintro (rfl | ⟨y, ⟨hyF, hy0⟩, rfl⟩)
            · exact ⟨by unfold Band3PathTemplateRes.isPlaced; simp [iEnd, show (2 * r.len.1 + 2) % 2 = 0 by omega], by simp [iEnd]⟩
            · exact ⟨by rw [← hEmbPl]; exact hyF, hy0⟩
        · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hF, hx0⟩
            by_cases hLt : x.1 < 2 * (r_pre.len.1 + 1) + 1
            · right; right; exact ⟨⟨x.1, hLt⟩, ⟨by rw [hEmbPl]; exact hF, hx0⟩, Fin.ext rfl⟩
            · have hOr : x.1 = 2 * r.len.1 + 1 ∨ x.1 = 2 * r.len.1 + 2 := by have := x.2; dsimp [r_pre, stkResPrefix] at *; omega
              rcases hOr with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Or.inl (Fin.ext h2))
          · rintro (rfl | rfl | ⟨y, ⟨hyF, hy0⟩, rfl⟩)
            · exact ⟨hMid.trans (Bool.eq_false_iff.mpr hM), by simp [iMid]⟩
            · exact ⟨by unfold Band3PathTemplateRes.isPlaced; simp [iEnd, show (2 * r.len.1 + 2) % 2 = 0 by omega], by simp [iEnd]⟩
            · exact ⟨by rw [← hEmbPl]; exact hyF, hy0⟩
      have hTailLe : stkResTailPFac hn M_dir RB2 r hLen k ≤
          (if r.template.midPlaced last_j = true then concreteRhoCell n k (band3RegionResCell (r.template.region iMid)) / (n : ℝ)
           else concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iMid)) *
             ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig iMid d = true),
               concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region iMid)) d) *
          (concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iEnd)) *
            ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig iEnd d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region iEnd)) d) := by
        dsimp only [stkResTailPFac, last_j]
        have hEndLe : band1SigProbStep M_dir n k (band3RegionResCell (r.template.region iEnd)) (r.template.sig iEnd) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iEnd)) ≤
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iEnd)) *
            ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig iEnd d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region iEnd)) d := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hSigLe _ _) (Real.exp_pos _).le
        have hEndNN : 0 ≤ band1SigProbStep M_dir n k (band3RegionResCell (r.template.region iEnd)) (r.template.sig iEnd) *
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iEnd)) :=
          mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> [exact concreteBeta1Cell_nonneg M_dir n k _ _; exact (Real.exp_pos _).le]) (Real.exp_pos _).le
        split_ifs
        · exact mul_le_mul_of_nonneg_left hEndLe (div_nonneg (concreteRhoCell_nonneg k _) (Nat.cast_nonneg _))
        · have hMidLe : band1SigProbStep M_dir n k (band3RegionResCell (r.template.region iMid)) (r.template.sig iMid) *
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iMid)) ≤
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region iMid)) *
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig iMid d = true),
                concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region iMid)) d := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hSigLe _ _) (Real.exp_pos _).le
          exact mul_le_mul hMidLe hEndLe hEndNN (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _))
      have hRestNN : 0 ≤ (∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_pre.template.region i)) / (n : ℝ)) *
          (∏ i ∈ r_pre.template.nonRootOpenSlots,
            concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)) *
            ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r_pre.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r_pre.template.region i)) d) :=
        mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg k _) (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _))
      refine le_trans (mul_le_mul_of_nonneg_right hTailLe hRestNN) ?_
      rw [hPlSub, hOpSub]; split_ifs with hM
      · rw [Finset.prod_insert hNotEmbMid.1, Finset.prod_insert hNotEmbEnd,
            Finset.prod_image (fun _ _ _ _ h => hEmbInj h), Finset.prod_image (fun _ _ _ _ h => hEmbInj h)]
        have hEq1 : (∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region (embed i))) / (n : ℝ)) =
            ∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_pre.template.region i)) / (n : ℝ) := rfl
        have hEq2 : (∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (embed i))) *
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig (embed i) d = true),
                concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (embed i))) d) =
            ∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)) *
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r_pre.template.sig i d = true),
                concreteBeta1Cell M_dir n k (band3RegionResCell (r_pre.template.region i)) d := rfl
        rw [hEq1, hEq2]; apply le_of_eq; dsimp only [iMid, iEnd, last_j]; ring
      · have hNotMidIn : iMid ∉ insert iEnd (r_pre.template.nonRootOpenSlots.image embed) := by
          intro h; rcases Finset.mem_insert.mp h with hEq | hIn
          · have := congrArg Fin.val hEq; dsimp [iMid, iEnd] at this; omega
          · exact hNotEmbMid.2 hIn
        rw [Finset.prod_insert hNotMidIn, Finset.prod_insert hNotEmbEnd,
            Finset.prod_image (fun _ _ _ _ h => hEmbInj h), Finset.prod_image (fun _ _ _ _ h => hEmbInj h)]
        have hEq1 : (∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region (embed i))) / (n : ℝ)) =
            ∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_pre.template.region i)) / (n : ℝ) := rfl
        have hEq2 : (∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region (embed i))) *
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig (embed i) d = true),
                concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region (embed i))) d) =
            ∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)) *
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r_pre.template.sig i d = true),
                concreteBeta1Cell M_dir n k (band3RegionResCell (r_pre.template.region i)) d := rfl
        rw [hEq1, hEq2]; apply le_of_eq; dsimp only [iMid, iEnd, last_j]; ring
    have hVFullEq : ∀ (r' : StkResIdx n p.R0 M_dir m_micro D₀ p.Mstk),
        stkResVScaleFull hn M_dir RB2 hm D₀ p.Mstk r' k =
          (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').card : ℝ) +
            stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r') *
          ((∏ i ∈ r'.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region i)) / (n : ℝ)) *
           (∏ i ∈ r'.template.nonRootOpenSlots,
              concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region i)) *
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r'.template.sig i d = true),
                concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region i)) d)) := fun r' => by
      unfold stkResVScaleFull stkResVScale
      have h1 : (∏ i ∈ r'.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r'.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region i))) =
          ∏ i ∈ r'.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region i)) / (n : ℝ) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
      have h2 : (∏ i ∈ r'.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region i))) *
          (∏ i ∈ r'.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r'.template.sig i d = true),
            concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region i)) d) =
          ∏ i ∈ r'.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region i)) *
            ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r'.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region i)) d :=
        Finset.prod_mul_distrib.symm
      calc _ = (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r').card : ℝ) +
                stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r') *
              (((∏ i ∈ r'.template.nonRootPlacedSlots, (1 : ℝ) / (n : ℝ)) *
                (∏ i ∈ r'.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r'.template.region i)))) *
               ((∏ i ∈ r'.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r'.template.region i))) *
                (∏ i ∈ r'.template.nonRootOpenSlots, ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r'.template.sig i d = true),
                  concreteBeta1Cell M_dir n k (band3RegionResCell (r'.template.region i)) d))) := by ring
        _ = _ := by rw [h1, h2]
    rw [hVFullEq r_pre, hVFullEq r]
    dsimp only [W_max]
    have hAssoc : (24 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * stkResTailPFac hn M_dir RB2 r hLen k) *
        ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).card : ℝ) +
          stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre) *
        ((∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_pre.template.region i)) / (n : ℝ)) *
         (∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)) *
            ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r_pre.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r_pre.template.region i)) d))) =
        ((24 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre).card : ℝ) +
            stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r_pre)) *
        (stkResTailPFac hn M_dir RB2 r hLen k *
          ((∏ i ∈ r_pre.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r_pre.template.region i)) / (n : ℝ)) *
           (∏ i ∈ r_pre.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r_pre.template.region i)) *
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r_pre.template.sig i d = true),
                concreteBeta1Cell M_dir n k (band3RegionResCell (r_pre.template.region i)) d))) := by ring
    rw [hAssoc]
    have hRes := mul_le_mul hGeoMul hSplitSlot
      (mul_nonneg hTF0 (mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (concreteRhoCell_nonneg k _) (Nat.cast_nonneg _))
        (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => concreteBeta1Cell_nonneg M_dir n k _ _))))
      (mul_nonneg (by positivity) (add_nonneg (Nat.cast_nonneg _) (stkResGeoEnv_nonneg hn p.R0 M_dir RB2 hm D₀ p.Mstk r)))
    linarith [show (((24 : ℝ) ^ p.Mstk + 24) *
          (((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
            stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r)) *
        ((∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
         (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) *
            ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d)) =
        ((24 : ℝ) ^ p.Mstk + 24) *
          ((((stkGeoRealizationsRes hn p.R0 M_dir RB2 hm D₀ p.Mstk r).card : ℝ) +
            stkResGeoEnv hn p.R0 M_dir RB2 hm D₀ p.Mstk r) *
          ((∏ i ∈ r.template.nonRootPlacedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
           (∏ i ∈ r.template.nonRootOpenSlots, concreteQSlCell hn M_dir RB2 k (band3RegionResCell (r.template.region i)) *
              ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
                concreteBeta1Cell M_dir n k (band3RegionResCell (r.template.region i)) d))) by ring]

end NoThreeInLine.Closure
