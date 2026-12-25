import NoThreeInLine.Closure.ConcreteConDriftPart1
import NoThreeInLine.Closure.ConcreteConDriftPart2

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

private lemma mem_filter_mp_any {α : Type*} {s : Finset α} {p : α → Prop}
    (d : DecidablePred p) {a : α} (h : a ∈ @Finset.filter α p d s) : a ∈ s ∧ p a :=
  (@Finset.mem_filter α p d s a).mp h

private lemma mem_filter_mpr_any {α : Type*} {s : Finset α} {p : α → Prop}
    (d : DecidablePred p) {a : α} (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p d s :=
  (@Finset.mem_filter α p d s a).mpr h

private lemma of_decide_eq_true_any {p : Prop} (d : Decidable p) (h : @decide p d = true) : p :=
  @of_decide_eq_true p d h

private lemma fin_cast_mem_iff {k₁ k₂ : ℕ} (hk : k₁ = k₂) {s : Finset (Fin k₂)} {x : Fin k₁} {y : Fin k₂}
    (hxy : x.1 = y.1) : Fin.cast hk x ∈ s ↔ y ∈ s := by
  rw [show Fin.cast hk x = y from Fin.ext hxy]

private lemma finProb_condExp_sub {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinProbSpace Ω) (ℱ : FinFiltration Ω) (k : ℕ) (X Y : Ω → ℝ) (ω : Ω) :
    μ.condExp ℱ k (fun ω' => X ω' - Y ω') ω = μ.condExp ℱ k X ω - μ.condExp ℱ k Y ω := by
  have hEq : (fun ω' : Ω => X ω' - Y ω') = (fun ω' : Ω => X ω' + (-1 : ℝ) * Y ω') := by
    funext ω'; ring
  rw [hEq, μ.condExp_add ℱ k, μ.condExp_const_mul ℱ k]; ring

private lemma real_mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2

private lemma oneStepWeight_prob_le_realHit_add {n : ℕ} {C L_idx : Type*} [Fintype L_idx] [DecidableEq L_idx]
    (spec : ThreeBandSpec n C L_idx) (k : ℕ) (st : FullProcessState n L_idx)
    {P : OneStepOutcome n L_idx → Prop} {A B : Finset (Fin n × Fin n)}
    (hSub : ∀ s : OneStepOutcome n L_idx, P s → s.1 ∈ A ∨ s.1 ∈ B) :
    (∑ s : OneStepOutcome n L_idx, if P s then oneStepWeight spec k st s else 0) ≤
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) A +
      realHitProb (spec.A_cur k) (spec.pCell k) (fun c => st.openSet ∩ spec.cellPts c) B := by
  rw [← oneStepWeight_realHit spec k st A, ← oneStepWeight_realHit spec k st B, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hNN := oneStepWeight_nonneg spec k st s
  by_cases hp : P s
  · rcases hSub s hp with ha | hb <;> by_cases ha' : s.1 ∈ A <;> by_cases hb' : s.1 ∈ B <;> simp_all <;> linarith
  · by_cases ha' : s.1 ∈ A <;> by_cases hb' : s.1 ∈ B <;> simp_all <;> linarith

private lemma sum6_sq_le (a1 a2 a3 a4 a5 a6 : ℝ) :
    (a1 + a2 + a3 + a4 + a5 + a6) ^ 2 ≤ 6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) := by
  nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4), sq_nonneg (a1 - a5), sq_nonneg (a1 - a6),
    sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a2 - a5), sq_nonneg (a2 - a6),
    sq_nonneg (a3 - a4), sq_nonneg (a3 - a5), sq_nonneg (a3 - a6),
    sq_nonneg (a4 - a5), sq_nonneg (a4 - a6), sq_nonneg (a5 - a6)]

private lemma finset_prod_lip {ι : Type*} (S : Finset ι) (x y : ι → ℝ) {B δ : ℝ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hx : ∀ a ∈ S, |x a| ≤ B) (hy : ∀ a ∈ S, |y a| ≤ B)
    (hd : ∀ a ∈ S, |y a - x a| ≤ δ) :
    |(∏ a ∈ S, y a) - (∏ a ∈ S, x a)| ≤ (S.card : ℝ) * B ^ S.card * δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hEq : y a * (∏ b ∈ s, y b) - x a * (∏ b ∈ s, x b) =
        (y a - x a) * (∏ b ∈ s, y b) + x a * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b)) := by ring
    rw [hEq]
    have hY : |∏ b ∈ s, y b| ≤ B ^ s.card := by
      rw [Finset.abs_prod]
      calc _ ≤ ∏ _b ∈ s, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun b hb => hy b (Finset.mem_insert_of_mem hb))
        _ = B ^ s.card := Finset.prod_const _
    have hIH := ih (fun b hb => hx b (Finset.mem_insert_of_mem hb)) (fun b hb => hy b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb))
    have h1 : |(y a - x a) * ∏ b ∈ s, y b| ≤ δ * B ^ s.card := by
      rw [abs_mul]; exact mul_le_mul (hd a (Finset.mem_insert_self _ _)) hY (abs_nonneg _) hδ
    have h2 : |x a * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b))| ≤ B * ((s.card : ℝ) * B ^ s.card * δ) := by
      rw [abs_mul]; exact mul_le_mul (hx a (Finset.mem_insert_self _ _)) hIH (abs_nonneg _) (by linarith)
    have hBt : B ^ s.card ≤ B ^ (s.card + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ B) s.card]
    have hTri := abs_add_le ((y a - x a) * ∏ b ∈ s, y b) (x a * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b)))
    have hBtδ : δ * B ^ s.card ≤ δ * B ^ (s.card + 1) := mul_le_mul_of_nonneg_left hBt hδ
    rw [pow_succ] at hBtδ ⊢; push_cast; nlinarith [pow_nonneg (by linarith : 0 ≤ B) s.card]

private lemma sum_oneStepWeight_virt {n : ℕ} {C L : Type*} [Fintype L] [DecidableEq L]
    (spec : ThreeBandSpec n C L) (j : ℕ) (st : FullProcessState n L)
    (hNE : ∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (g : (L → Bool) → ℝ) :
    (∑ s : OneStepOutcome n L, oneStepWeight spec j st s * g s.2.1) =
    ∑ v : L → Bool, bernWeight (pVirtOfState spec j st) v * g v := by
  unfold oneStepWeight; rw [Fintype.sum_prod_type]
  have hIn : ∀ w : Fin n × Fin n,
      (∑ vt : (L → Bool) × ((Fin n × Fin n) → Bool),
        oneStepPickProb spec j st w * bernWeight (pVirtOfState spec j st) vt.1 *
          bernWeight (pThinOfState spec j st) vt.2 * g vt.1) =
      oneStepPickProb spec j st w * ∑ v : L → Bool, bernWeight (pVirtOfState spec j st) v * g v := fun w => by
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
    have hF : ∀ t : (Fin n × Fin n) → Bool,
        oneStepPickProb spec j st w * bernWeight (pVirtOfState spec j st) v *
          bernWeight (pThinOfState spec j st) t * g v =
        (oneStepPickProb spec j st w * (bernWeight (pVirtOfState spec j st) v * g v)) *
          bernWeight (pThinOfState spec j st) t := fun _ => by ring
    simp_rw [hF, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
  simp_rw [hIn, ← Finset.sum_mul, oneStepPickProb_sum_one spec j st hNE, one_mul]

private lemma sum_oneStepWeight_thin {n : ℕ} {C L : Type*} [Fintype L] [DecidableEq L]
    (spec : ThreeBandSpec n C L) (j : ℕ) (st : FullProcessState n L)
    (hNE : ∀ c ∈ spec.A_cur j, (st.openSet ∩ spec.cellPts c).card ≠ 0)
    (g : ((Fin n × Fin n) → Bool) → ℝ) :
    (∑ s : OneStepOutcome n L, oneStepWeight spec j st s * g s.2.2) =
    ∑ t : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j st) t * g t := by
  unfold oneStepWeight; rw [Fintype.sum_prod_type]
  have hIn : ∀ w : Fin n × Fin n,
      (∑ vt : (L → Bool) × ((Fin n × Fin n) → Bool),
        oneStepPickProb spec j st w * bernWeight (pVirtOfState spec j st) vt.1 *
          bernWeight (pThinOfState spec j st) vt.2 * g vt.2) =
      oneStepPickProb spec j st w * ∑ t : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j st) t * g t := fun w => by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
    have hF : ∀ v : L → Bool,
        oneStepPickProb spec j st w * bernWeight (pVirtOfState spec j st) v *
          bernWeight (pThinOfState spec j st) t * g t =
        (oneStepPickProb spec j st w * (bernWeight (pThinOfState spec j st) t * g t)) *
          bernWeight (pVirtOfState spec j st) v := fun _ => by ring
    simp_rw [hF, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
  simp_rw [hIn, ← Finset.sum_mul, oneStepPickProb_sum_one spec j st hNE, one_mul]

private lemma conRes_Fpl_card_le
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    {C_con : ℝ} (hCcon : 0 ≤ C_con)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con j st)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hOpenLive : ∀ i ∈ r.freeOpenSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)).card : ℝ)) ≤
      (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
  intro p hn D
  cases r
  case' tier0 v z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 v z T
  case' tier1 L₁ z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
  case' tier2 L₁ L₂ T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
  all_goals
    have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
          (∀ i ∈ r₀.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)) ⊆
        (Finset.univ : Finset (Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0)).biUnion fun σ =>
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩)).filter
            fun f => IsBand3StateValidRes ⟨r₀.template.midPlaced, r₀.template.region, σ⟩
              (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩).isPinnedSlot st f := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hfOp⟩
      refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, ?_, ?_⟩⟩
      · intro i _ hPl; exact hfPl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩)
      · intro i hNP hOp; exact ⟨hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hNP⟩), rfl⟩
    have hSum : ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
          (∀ i ∈ r₀.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)).card : ℝ)) ≤
        ∑ σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
          conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩) st := by
      have hC : ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
          (∀ i ∈ r₀.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)).card : ℝ)) ≤
          ∑ σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
            (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩)).filter
              fun f => IsBand3StateValidRes ⟨r₀.template.midPlaced, r₀.template.region, σ⟩
                (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩).isPinnedSlot st f).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      refine le_trans hC (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
      unfold conResRawCount band3PathCountRes conResGeo
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact congrArg Nat.cast (congrArg Finset.card (by
        ext f; exact ⟨fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf),
          fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf)⟩))
    have hEach : ∀ σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
        conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩) st ≤
        C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j := fun σ => by
      let r_σ := r₀.withTemplate ⟨r₀.template.midPlaced, r₀.template.region, σ⟩
      have hVSEq : conResVScale hn M_dir RB2 R_bdy hm D₀ r_σ j = conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j := rfl
      rw [← hVSEq]; exact hConSame r_σ (fun i hi => hOpenLive i hi) hBdyLive
    have hCardS : ((Fintype.card (Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
      rw [hSig, ← pow_mul]; push_cast
      have hPL : r₀.pathLen ≤ M := by dsimp [r₀, ConResIdx.pathLen]; omega
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))
    calc _ ≤ ∑ _σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0, C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j :=
          le_trans hSum (Finset.sum_le_sum fun σ _ => hEach σ)
      _ = ((Fintype.card (Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0) : ℕ) : ℝ) * (C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * (C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j) :=
          mul_le_mul_of_nonneg_right hCardS (mul_nonneg hCcon (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r₀ j).le)
      _ = _ := by ring

private lemma conRes_Fnew_card_le (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ} (hn3 : 3 ≤ n) (hm : 0 < m_micro)
    {C_con : ℝ} (hCcon : 0 ≤ C_con)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con j st)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (j_mid : Fin r.pathLen) (hPlJ : r.template.midPlaced j_mid = true)
    (hPropC0 : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j_mid))) ∧
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j_mid))))
    (hOpenLive : ∀ i ∈ r.freeOpenSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ st.placed ∧ z ∉ st.placed
      | .tier1 L₁ z _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ st.placed
      | .tier2 L₁ L₂ _ => (st.placed ∩ bdyLinePts L₁).card < 2 ∧ (st.placed ∩ bdyLinePts L₂).card < 2) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let i₀ := midSlot j_mid
    let c₀ := band3RegionResCell (r.template.region i₀)
    ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ r.template.placedSlots.erase i₀, f i ∈ st.placed) ∧
        f i₀ ∈ st.openSet ∧
        (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)).card : ℝ)) ≤
      (2 : ℝ) ^ (D * (2 * M + 1)) * C_con *
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
  intro p hn D i₀ c₀
  cases r
  case' tier0 v z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 v z T
  case' tier1 L₁ z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
  case' tier2 L₁ L₂ T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
  all_goals
    let r0 := conResUnplace r₀ j_mid (fun _ => false)
    have hP0 := conResUnplace_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r₀ j_mid hPlJ (fun _ => false) j
    have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
          (∀ i ∈ r₀.template.placedSlots.erase i₀, f i ∈ st.placed) ∧ f i₀ ∈ st.openSet ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)) ⊆
        (Finset.univ : Finset (Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0)).biUnion fun σ =>
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨Function.update r₀.template.midPlaced j_mid false, r₀.template.region, σ⟩)).filter
            fun f => IsBand3StateValidRes ⟨Function.update r₀.template.midPlaced j_mid false, r₀.template.region, σ⟩
              (r₀.withTemplate ⟨Function.update r₀.template.midPlaced j_mid false, r₀.template.region, σ⟩).isPinnedSlot st f := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfPl, hMidO, hfOp⟩
      refine Finset.mem_biUnion.mpr ⟨fun i => siteStateSig st (f i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfG, ?_, ?_⟩⟩
      · intro i _ hPl'
        have hiM : i ∈ r₀.template.placedSlots.erase i₀ :=
          (fin_cast_mem_iff _ rfl).mp ((hP0.2.1 i).mp (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hPl'⟩))
        exact hfPl i hiM
      · intro i hNP' hOp'
        have hiM : i ∈ insert i₀ r₀.freeOpenSlots :=
          (fin_cast_mem_iff _ rfl).mp ((hP0.2.2.1 i).mp (mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hOp'⟩, hNP'⟩))
        rcases Finset.mem_insert.mp hiM with rfl | hiO
        · exact ⟨hMidO, rfl⟩
        · exact ⟨hfOp i hiO, rfl⟩
    have hSum : ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
          (∀ i ∈ r₀.template.placedSlots.erase i₀, f i ∈ st.placed) ∧ f i₀ ∈ st.openSet ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)).card : ℝ)) ≤
        ∑ σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
          conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨Function.update r₀.template.midPlaced j_mid false, r₀.template.region, σ⟩) st := by
      have hC : ((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀).filter fun f =>
          (∀ i ∈ r₀.template.placedSlots.erase i₀, f i ∈ st.placed) ∧ f i₀ ∈ st.openSet ∧ (∀ i ∈ r₀.freeOpenSlots, f i ∈ st.openSet)).card : ℝ)) ≤
          ∑ σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
            (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨Function.update r₀.template.midPlaced j_mid false, r₀.template.region, σ⟩)).filter
              fun f => IsBand3StateValidRes ⟨Function.update r₀.template.midPlaced j_mid false, r₀.template.region, σ⟩
                (r₀.withTemplate ⟨Function.update r₀.template.midPlaced j_mid false, r₀.template.region, σ⟩).isPinnedSlot st f).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
      refine le_trans hC (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
      unfold conResRawCount band3PathCountRes conResGeo
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact congrArg Nat.cast (congrArg Finset.card (by
        ext f; exact ⟨fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf),
          fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf)⟩))
    have hEach : ∀ σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
        conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (r₀.withTemplate ⟨Function.update r₀.template.midPlaced j_mid false, r₀.template.region, σ⟩) st ≤
        C_con * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j) := fun σ => by
      let r_σ := r₀.withTemplate ⟨Function.update r₀.template.midPlaced j_mid false, r₀.template.region, σ⟩
      have hVSEq : conResVScale hn M_dir RB2 R_bdy hm D₀ r_σ j = conResVScale hn M_dir RB2 R_bdy hm D₀ r0 j := rfl
      rw [← hP0.2.2.2.2.1, ← hVSEq]
      refine hConSame r_σ (fun i hi => ?_) hBdyLive
      have hiM : i ∈ insert i₀ r₀.freeOpenSlots :=
        (fin_cast_mem_iff _ rfl).mp ((hP0.2.2.1 i).mp hi)
      rcases Finset.mem_insert.mp hiM with rfl | hiO
      · exact hPropC0
      · exact hOpenLive i hiO
    have hCardS : ((Fintype.card (Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have hSig : Fintype.card (Band1StateSig p.R0) = 2 ^ D := by unfold Band1StateSig; rw [Fintype.card_fun, Fintype.card_bool]
      rw [hSig, ← pow_mul]; push_cast
      have hPL : r₀.pathLen ≤ M := by dsimp [r₀, ConResIdx.pathLen]; omega
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by omega))
    calc _ ≤ ∑ _σ : Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0,
            C_con * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j) :=
          le_trans hSum (Finset.sum_le_sum fun σ _ => hEach σ)
      _ = ((Fintype.card (Fin (2 * r₀.pathLen + 1) → Band1StateSig p.R0) : ℕ) : ℝ) *
            (C_con * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (D * (2 * M + 1)) *
            (C_con * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r₀ j)) :=
          mul_le_mul_of_nonneg_right hCardS
            (mul_nonneg hCcon (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r₀ j).le))
      _ = _ := by ring

private lemma conRes_Fnew_sum_sigMatch (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (j_mid : Fin r.pathLen) (hPlJ : r.template.midPlaced j_mid = true) :
    let p := certScheduleBaseActual
    let i₀ := midSlot j_mid
    let F_new := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ r.template.placedSlots.erase i₀, f i ∈ st.placed) ∧
      f i₀ ∈ st.openSet ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
    let sigMatch : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop :=
      fun f => ∀ i ∈ r.freeOpenSlots, siteStateSig st (f i) = r.template.sig i
    (∑ f ∈ F_new, if sigMatch f then (1 : ℝ) else 0) =
      ∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st := by
  intro p i₀ F_new sigMatch
  cases r
  case' tier0 v z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 v z T
  case' tier1 L₁ z T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
  case' tier2 L₁ L₂ T => let r₀ : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
  all_goals
    have hEach : ∀ σ : Band1StateSig p.R0,
        conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r₀ j_mid σ) st =
        ∑ f ∈ F_new, if sigMatch f ∧ siteStateSig st (f i₀) = σ then (1 : ℝ) else 0 := fun σ => by
      have hP := conResUnplace_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r₀ j_mid hPlJ σ 0
      unfold conResRawCount band3PathCountRes
      have hGeoEq : band3GeoRealizationsRes hn p.R0 M_dir RB2 hm D₀
            (conResUnplace r₀ j_mid σ).template (conResUnplace r₀ j_mid σ).isPinnedSlot
            (conResBdyPred RB2 R_bdy (conResUnplace r₀ j_mid σ)) =
          conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀ := by
        unfold conResGeo
        ext f; exact ⟨fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf),
          fun hf => mem_filter_mpr_any _ (mem_filter_mp_any _ hf)⟩
      rw [hGeoEq]
      have hSubF : F_new ⊆ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r₀ := Finset.filter_subset _ _
      refine Eq.trans (Finset.sum_subset hSubF fun f hfG hfNot => if_neg fun hVal => hfNot ?_).symm ?_
      · refine Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, ?_, fun i hi => ?_⟩
        · have hiPl' : i ∈ (conResUnplace r₀ j_mid σ).template.placedSlots := (hP.2.1 i).mpr ((fin_cast_mem_iff _ rfl).mpr hi)
          exact hVal.1 i ((conResUnplace r₀ j_mid σ).not_isPinnedSlot_of_mem_placedSlots hiPl') (mem_filter_mp_any _ hiPl').2
        · have hiOp' : i₀ ∈ (conResUnplace r₀ j_mid σ).freeOpenSlots := (hP.2.2.1 i₀).mpr ((fin_cast_mem_iff _ rfl).mpr (Finset.mem_insert_self i₀ r₀.freeOpenSlots))
          exact (hVal.2 i₀ (mem_filter_mp_any _ hiOp').2 (mem_filter_mp_any _ (mem_filter_mp_any _ hiOp').1).2).1
        · have hiOp' : i ∈ (conResUnplace r₀ j_mid σ).freeOpenSlots := (hP.2.2.1 i).mpr ((fin_cast_mem_iff _ rfl).mpr (Finset.mem_insert_of_mem hi))
          exact (hVal.2 i (mem_filter_mp_any _ hiOp').2 (mem_filter_mp_any _ (mem_filter_mp_any _ hiOp').1).2).1
      · refine Finset.sum_congr rfl fun f hf => if_congr ?_ rfl rfl
        rcases Finset.mem_filter.mp hf with ⟨_, hPlF, hMidO, hAllO⟩
        constructor
        · intro hVal; refine ⟨fun i hi => ?_, ?_⟩
          · have hiOp' : i ∈ (conResUnplace r₀ j_mid σ).freeOpenSlots := (hP.2.2.1 i).mpr ((fin_cast_mem_iff _ rfl).mpr (Finset.mem_insert_of_mem hi))
            have hS := (hVal.2 i (mem_filter_mp_any _ hiOp').2 (mem_filter_mp_any _ (mem_filter_mp_any _ hiOp').1).2).2
            have hNe : i ≠ i₀ := fun h => hP.2.2.2.1 (by dsimp only [i₀] at h; rwa [← h])
            rw [hS]; exact Function.update_of_ne hNe σ r₀.template.sig
          · have hiOp' : i₀ ∈ (conResUnplace r₀ j_mid σ).freeOpenSlots := (hP.2.2.1 i₀).mpr ((fin_cast_mem_iff _ rfl).mpr (Finset.mem_insert_self i₀ r₀.freeOpenSlots))
            have hS := (hVal.2 i₀ (mem_filter_mp_any _ hiOp').2 (mem_filter_mp_any _ (mem_filter_mp_any _ hiOp').1).2).2
            rw [hS]; exact Function.update_self i₀ σ r₀.template.sig
        · rintro ⟨hSM, hS0⟩; constructor
          · intro i _ hPl'
            have hiM : i ∈ r₀.template.placedSlots.erase i₀ :=
              (fin_cast_mem_iff _ rfl).mp ((hP.2.1 i).mp (mem_filter_mpr_any _ ⟨Finset.mem_univ _, hPl'⟩))
            exact hPlF i hiM
          · intro i hNP' hOp'
            have hiM : i ∈ insert i₀ r₀.freeOpenSlots :=
              (fin_cast_mem_iff _ rfl).mp ((hP.2.2.1 i).mp (mem_filter_mpr_any _ ⟨mem_filter_mpr_any _ ⟨Finset.mem_univ _, hOp'⟩, hNP'⟩))
            rcases Finset.mem_insert.mp hiM with rfl | hiO
            · refine ⟨hMidO, ?_⟩; rw [hS0]; exact (Function.update_self i₀ σ r₀.template.sig).symm
            · refine ⟨hAllO i hiO, ?_⟩; rw [hSM i hiO]
              have hNe : i ≠ i₀ := fun h => hP.2.2.2.1 (by dsimp only [i₀] at h; rwa [← h])
              exact (Function.update_of_ne hNe σ r₀.template.sig).symm
    have hRHS : (∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r₀ j_mid σ) st) =
        ∑ f ∈ F_new, ∑ σ : Band1StateSig p.R0, if sigMatch f ∧ siteStateSig st (f i₀) = σ then (1 : ℝ) else 0 := by
      rw [Finset.sum_congr rfl fun σ _ => hEach σ, Finset.sum_comm]
    rw [hRHS]; refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hSM : sigMatch f
    · rw [if_pos hSM, Finset.sum_eq_single (siteStateSig st (f i₀))]
      · rw [if_pos ⟨hSM, rfl⟩]
      · intro σ _ hne; exact if_neg (fun h => hne h.2.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hSM]; exact (Finset.sum_eq_zero fun σ _ => if_neg (fun h => hSM h.1)).symm

private lemma conRes_slotWtAt_unplace_le_vScale
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (j_mid : Fin r.pathLen) :
    let p := certScheduleBaseActual
    let P_old' : Finset (Fin r.pathLen) := (Finset.univ.filter fun t => r.template.midPlaced t = true).erase j_mid
    conResGeoFloor r *
      ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old' r.template.region i ≤
    conResVScale hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid (fun _ => false)) j := by
  intro p P_old'
  cases r
  case' tier0 v z T => let r' : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier0 v z T
  case' tier1 L₁ z T => let r' : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier1 L₁ z T
  case' tier2 L₁ L₂ T => let r' : ConResIdx n p.R0 M_dir m_micro D₀ M := .tier2 L₁ L₂ T
  all_goals
    have hBase := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm (conResUnplace r' j_mid (fun _ => false))
    refine le_trans (le_of_eq ?_) hBase
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    unfold slotWtAt
    split_ifs
    · rfl
    · rename_i hL hR
      exfalso; apply hR
      rcases hL with ⟨t, ht, hEq⟩
      refine ⟨t, mem_filter_mpr_any _ ⟨Finset.mem_univ _, ?_⟩, hEq⟩
      rcases Finset.mem_erase.mp ht with ⟨htNe, htM⟩
      have htPl := (mem_filter_mp_any _ htM).2
      dsimp only [r', conResUnplace, ConResIdx.withTemplate, ConResIdx.template] at htPl ⊢
      rw [Function.update_of_ne htNe]; exact htPl
    · rename_i hL hR
      exfalso; apply hL
      rcases hR with ⟨t, ht, hEq⟩
      have htPl := (mem_filter_mp_any _ ht).2
      dsimp only [r', conResUnplace, ConResIdx.withTemplate, ConResIdx.template] at htPl
      by_cases hEqJ : t = j_mid
      · rw [hEqJ, Function.update_self] at htPl; cases htPl
      · unfold Function.update at htPl
        split_ifs at htPl with hEqJ'
        · exact absurd hEqJ' hEqJ
        · exact ⟨t, Finset.mem_erase.mpr ⟨hEqJ, mem_filter_mpr_any _ ⟨Finset.mem_univ _, htPl⟩⟩, hEq⟩
    · rfl

/-- Any distinct pair `(u, w)` lying on the same Band-1 line `band1LineOfPtDir d u` has `bdyLineHeight (u, w) ≤ R0`. -/
private lemma bdyLineHeight_le_R0_of_mem_band1Line {n R0 : ℕ} (d : PaperBand1DirIdx R0)
    {u w : Fin n × Fin n} (hne : u ≠ w)
    (hw : w ∈ latticeLinePts (band1LineOfPtDir d u).dir (band1LineOfPtDir d u).toLatticeIntercept) :
    bdyLineHeight (u, w) ≤ R0 := by
  have hdDir : isPaperBand1Dir R0 d.1 := (Finset.mem_filter.mp d.2).2
  have hdProps : IsPrimitiveVec d.1 ∧ rInfVec d.1 ≤ R0 := by
    rcases hdDir with ⟨h1R, hEq | hEq⟩ | ⟨hPr, _, hLe, _, _⟩
    · rw [hEq]; exact ⟨by unfold IsPrimitiveVec; decide, by unfold rInfVec; simpa using h1R⟩
    · rw [hEq]; exact ⟨by unfold IsPrimitiveVec; decide, by unfold rInfVec; simpa using h1R⟩
    · exact ⟨hPr, hLe⟩
  have huL : u ∈ latticeLinePts (band1LineOfPtDir d u).dir (band1LineOfPtDir d u).toLatticeIntercept :=
    mem_latticeLinePts_band1LineOfPtDir d u
  have huEq := (Finset.mem_filter.mp huL).2
  have hwEq := (Finset.mem_filter.mp hw).2
  set v : ℤ × ℤ := ((w.1.1 : ℤ) - (u.1.1 : ℤ), (w.2.1 : ℤ) - (u.2.1 : ℤ))
  have hvNe : v ≠ (0, 0) := by
    intro h0; apply hne
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    dsimp [v] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hDetV : det2 d.1 v = 0 := by
    unfold det2; dsimp only [v]; change d.1.1 * ((w.2.1 : ℤ) - (u.2.1 : ℤ)) - d.1.2 * ((w.1.1 : ℤ) - (u.1.1 : ℤ)) = 0
    have h1 : d.1.1 * (u.2.1 : ℤ) - d.1.2 * (u.1.1 : ℤ) = (band1LineOfPtDir d u).toLatticeIntercept := huEq
    have h2 : d.1.1 * (w.2.1 : ℤ) - d.1.2 * (w.1.1 : ℤ) = (band1LineOfPtDir d u).toLatticeIntercept := hwEq
    linarith
  have hDetP : det2 d.1 (primVec v) = 0 := by
    have h1 := hDetV
    rw [← mul_primVec_eq v, det2_smul_right] at h1
    have hg : ((gcdVec v : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (gcdVec_pos_of_ne_zero hvNe).ne'
    exact (mul_eq_zero.mp h1).resolve_left hg
  have hParam : ∃ t : ℤ, (t * d.1.1, t * d.1.2) = primVec v := by
    have hBez : ((Int.gcd d.1.1 d.1.2 : ℕ) : ℤ) =
        d.1.1 * Int.gcdA d.1.1 d.1.2 + d.1.2 * Int.gcdB d.1.1 d.1.2 :=
      Int.gcd_eq_gcd_ab d.1.1 d.1.2
    have hG1 : Int.gcd d.1.1 d.1.2 = 1 := hdProps.1
    rw [hG1] at hBez
    refine ⟨(primVec v).1 * Int.gcdA d.1.1 d.1.2 + (primVec v).2 * Int.gcdB d.1.1 d.1.2, ?_⟩
    unfold det2 at hDetP
    exact Prod.ext
      (by linear_combination (primVec v).1 * hBez.symm + Int.gcdB d.1.1 d.1.2 * hDetP)
      (by linear_combination (primVec v).2 * hBez.symm - Int.gcdA d.1.1 d.1.2 * hDetP)
  rcases hParam with ⟨t, hParam⟩
  have hPrimV : IsPrimitiveVec (primVec v) := isPrimitiveVec_primVec hvNe
  have htDvd : t.natAbs ∣ 1 := by
    have hG : Int.gcd (primVec v).1 (primVec v).2 = 1 := hPrimV
    have h1 : t.natAbs ∣ (primVec v).1.natAbs := by
      rw [← congrArg Prod.fst hParam, Int.natAbs_mul]; exact dvd_mul_right _ _
    have h2 : t.natAbs ∣ (primVec v).2.natAbs := by
      rw [← congrArg Prod.snd hParam, Int.natAbs_mul]; exact dvd_mul_right _ _
    rw [← hG]; exact Nat.dvd_gcd h1 h2
  have ht1 : t.natAbs = 1 := Nat.eq_one_of_dvd_one htDvd
  have hRInf : rInfVec (primVec v) = rInfVec d.1 := by
    rw [← hParam]; unfold rInfVec; dsimp only; simp only [Int.natAbs_mul, ht1, one_mul]
  unfold bdyLineHeight
  change rInfVec (primVec v) ≤ R0
  rw [hRInf]; exact hdProps.2

/-- Direct `pickC * qHat` accuracy and `pickC * (n * qSl)` upper bound from `¬ ruleGloEgloQ`,
    with ZERO `qDen` ratio distortion! -/
lemma pickC_mul_qHat_sub_u_div_sq_le (p : ScheduleBase) {n : ℕ} (hn3 : 3 ≤ n) (M_dir RB2 : ℕ)
    {c_Q c_beta ε_area : ℝ} (hcQ0 : 0 ≤ c_Q) (hcBetaPos : 0 < c_beta)
    (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2)
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset p.R0 M_dir, 0 < polyArea p.R0 M_dir c →
      let m := egloMicroGridM p n
      let hm : 0 < m := egloMicroGridM_pos p n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) p.R0 M_dir hm ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c).card : ℝ))
    (k : Fin (Nat.floor (certMass * (n : ℝ)) + 1)) (hkLt : k.1 < Nat.floor (certMass * (n : ℝ)))
    (pref : Fin (k.1 + 1) → FullProcessState n (PaperBand1LineIdx n p.R0))
    (hNotQ : ¬ ruleGloEgloQ p (by omega : 0 < n) M_dir RB2 c_Q k pref)
    (hTolHalf : 3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta)
    (c₁ : PaperRefinedCell p.R0)
    (hArea1 : (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c₁).card ≠ 0 →
      0 < polyArea p.R0 M_dir c₁ ∧
      |polyArea p.R0 M_dir c₁ * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c₁).card : ℝ) - 1| ≤ ε_area)
    (hBeta1 : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₁.band1Band d))
    (hC1NE : (paperRefinedCellPts (by omega : 0 < n) p.R0 M_dir c₁).card ≠ 0) :
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let st := pref (Fin.last k.1)
    let qSl1 := concreteQSlHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₁
    let pickC1 : ℝ := if c₁ ∈ spec.A_cur k.1 then
      spec.pCell k.1 c₁ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ) else 0
    let qHat1 := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 k.1 c₁
    let u1 := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
      certStageMass (certStageOfStep n k.1) c₁
    let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)
    (c₁ ∈ spec.A_cur k.1 →
      |pickC1 * qHat1 - u1 / ((n : ℝ) ^ 2)| ≤ (u1 / ((n : ℝ) ^ 2)) * errPick ∧
      pickC1 * ((n : ℝ) * qSl1) ≤ (1 + errPick) * (u1 / ((n : ℝ) * c_beta))) ∧
    (c₁ ∉ spec.A_cur k.1 → c₁ ∈ paperRefinedCellFinset p.R0 M_dir → pickC1 = 0 ∧ u1 = 0) := by
  intro hn spec st qSl1 pickC1 qHat1 u1 errPick
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hC1Area := (hArea1 hC1NE).1
  constructor
  · intro hAct
    have hProp := paperRefinedCell_active_properties hkLt hAct
    have hc₁Fin : c₁ ∈ paperRefinedCellFinset p.R0 M_dir := hProp.1
    have hc₁Live : paperRefinedCellIsLive p.R0 c₁ := hProp.2.2.1
    have hkEx1 : k.1 ≤ paperRefinedCellExitTick n p.R0 c₁ := hProp.2.2.2
    let m := egloMicroGridM p n
    let hm : 0 < m := egloMicroGridM_pos p n
    let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
      (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).Nonempty
    set N1 : ℝ := ((paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)
    set Q1 : ℝ := ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₁).card : ℝ)
    have hN1Pos : 0 < N1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC1NE)
    have hqSl1Pos : 0 < qSl1 := Real.exp_pos _
    have hqHat1Pos : 0 < qHat1 := by
      dsimp only [qHat1, concreteQHatGen]; exact mul_pos (lt_of_lt_of_le hcBetaPos hBeta1) hqSl1Pos
    have hAbsQ : |Q1 - N1 * qHat1| ≤ 3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * N1 * qSl1 := by
      have hOpenPart : Q1 = ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0,
          egloQOpen hn p.R0 M_dir hm st ⟨c₁, ij.1, ij.2⟩ σ := by
        have h1 : Q1 = ∑ ij : Fin m × Fin m,
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
          dsimp only [Q1]; exact_mod_cast (sum_inter_microSubCellPts_card hn p.R0 M_dir hm c₁ st.openSet).symm
        rw [h1]
        have hF : (∑ ij : Fin m × Fin m,
            ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ)) =
            ∑ ij ∈ nonEmptySq, ((st.openSet ∩ microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
          have hE : microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNE⟩)
          rw [hE, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
        rw [hF]; refine Finset.sum_congr rfl fun ij _ => ?_
        unfold egloQOpen; exact_mod_cast (sum_stateLabeledOpenSet_card st (microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩)).symm
      have hRefPart : N1 * qHat1 = ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0,
          (((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
            band1SigProbStep M_dir n k.1 c₁ σ * qSl1) := by
        have hCardPart : N1 = ∑ ij ∈ nonEmptySq, ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
          have h1 := sum_inter_microSubCellPts_card hn p.R0 M_dir hm c₁ Finset.univ
          simp only [Finset.univ_inter] at h1
          have h1R : N1 = ∑ ij : Fin m × Fin m, ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) := by
            dsimp only [N1]; exact_mod_cast h1.symm
          rw [h1R]; symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hNot => ?_
          have hE : microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩ = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp fun hNE => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ ij, hNE⟩)
          rw [hE, Finset.card_empty, Nat.cast_zero]
        rw [hCardPart, Finset.sum_mul]; refine Finset.sum_congr rfl fun ij _ => ?_
        dsimp only [qHat1, concreteQHatGen]
        change ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
          ((∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n k.1 d.1 (c₁.band1Band d)) * qSl1) = _
        rw [← sum_band1SigProbStep_eq_prod k.1 c₁, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
      rw [hOpenPart, hRefPart, ← Finset.sum_sub_distrib]
      have hSc := hScaleSum c₁ hc₁Fin hC1Area
      have hCoeffNN : 0 ≤ c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) :=
        mul_nonneg hcQ0 (Real.rpow_nonneg (egloEClock_pos p n k.1).le _)
      calc |∑ ij ∈ nonEmptySq, ((∑ σ, egloQOpen hn p.R0 M_dir hm st ⟨c₁, ij.1, ij.2⟩ σ) -
              (∑ σ, ((microSubCellPts hn p.R0 M_dir hm ⟨c₁, ij.1, ij.2⟩).card : ℝ) *
                band1SigProbStep M_dir n k.1 c₁ σ * qSl1))|
          ≤ ∑ ij ∈ nonEmptySq, ∑ σ : Band1StateSig p.R0,
              |egloDeltaQ hn p.R0 M_dir RB2 hm p.C0 p.uMax p.eta1 k.1 st ⟨c₁, ij.1, ij.2⟩ σ| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ij _ => ?_)
            rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ij ∈ nonEmptySq, (qSl1 * (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * egloScaleB n m)) :=
            Finset.sum_le_sum fun ij _ => eglo_not_egloQ_micro_le p hn M_dir RB2 k pref hNotQ c₁ hc₁Fin hc₁Live hkEx1 ij.1 ij.2
        _ = (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * ((nonEmptySq.card : ℝ) * egloScaleB n m) * qSl1 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) * (3 * N1) * qSl1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSc hCoeffNN) hqSl1Pos.le
        _ = 3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * N1 * qSl1 := by ring
    set η_Q : ℝ := (3 / c_beta) * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)
    have hηNN : 0 ≤ η_Q := mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hcBetaPos.le) hcQ0)
      (Real.rpow_nonneg (egloEClock_pos p n k.1).le _)
    have hηHalf : η_Q ≤ 1 / 2 := by
      have hEq : η_Q = (3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5)) / c_beta := by dsimp [η_Q]; ring
      rw [hEq, div_le_iff₀ hcBetaPos]; linarith
    have hAbsRel : |Q1 - N1 * qHat1| ≤ η_Q * (N1 * qHat1) := by
      have hqHatGe : c_beta * qSl1 ≤ qHat1 := mul_le_mul_of_nonneg_right hBeta1 hqSl1Pos.le
      have hMul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqHatGe hN1Pos.le) hηNN
      have hEq : η_Q * (N1 * (c_beta * qSl1)) = 3 * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) * N1 * qSl1 := by
        dsimp [η_Q]; field_simp [hcBetaPos.ne']
      linarith
    have hQ1Lo : (1 / 2 : ℝ) * (N1 * qHat1) ≤ Q1 := by nlinarith [(abs_le.mp hAbsRel).1, mul_pos hN1Pos hqHat1Pos, hηHalf]
    have hQ1Pos : 0 < Q1 := lt_of_lt_of_le (by positivity) hQ1Lo
    set r_area : ℝ := polyArea p.R0 M_dir c₁ * ((n : ℝ) ^ 2) / N1
    set r_open : ℝ := (N1 * qHat1) / Q1
    have hrAreaDiff : |r_area - 1| ≤ ε_area := (hArea1 hC1NE).2
    have hrOpenDiff : |r_open - 1| ≤ 2 * η_Q := by
      have hEq : r_open - 1 = (N1 * qHat1 - Q1) / Q1 := by dsimp [r_open]; field_simp [hQ1Pos.ne']
      rw [hEq, abs_div, abs_of_pos hQ1Pos, abs_sub_comm]
      calc |Q1 - N1 * qHat1| / Q1
          ≤ (η_Q * (N1 * qHat1)) / ((1 / 2 : ℝ) * (N1 * qHat1)) :=
            div_le_div₀ (by positivity) hAbsRel (by positivity) hQ1Lo
        _ = 2 * η_Q := by field_simp [(mul_pos hN1Pos hqHat1Pos).ne']
    have hrOpenLe2 : |r_open| ≤ 2 := by have := abs_le.mp hrOpenDiff; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hProdId : pickC1 * qHat1 - u1 / ((n : ℝ) ^ 2) = (u1 / ((n : ℝ) ^ 2)) * (r_area * r_open - 1) := by
      dsimp only [pickC1]; rw [if_pos hAct]
      have hPCell : spec.pCell k.1 c₁ = u1 * polyArea p.R0 M_dir c₁ :=
        unifiedStagePCellGen_eq_vel_mul_polyArea _ _ _ p.R0 M_dir (certStageOfStep n k.1) hAct
      rw [hPCell]
      change (u1 * polyArea p.R0 M_dir c₁ / Q1) * qHat1 - u1 / ((n : ℝ) ^ 2) =
        (u1 / ((n : ℝ) ^ 2)) * ((polyArea p.R0 M_dir c₁ * ((n : ℝ) ^ 2) / N1) * ((N1 * qHat1) / Q1) - 1)
      field_simp [hQ1Pos.ne', hN1Pos.ne', hnPos.ne']
    have hSplit : |r_area * r_open - 1| ≤ errPick := by
      have hId : r_area * r_open - 1 = (r_area - 1) * r_open + (r_open - 1) := by ring
      rw [hId]
      have t1 : |(r_area - 1) * r_open| ≤ 2 * ε_area := by
        rw [abs_mul]; have := mul_le_mul hrAreaDiff hrOpenLe2 (abs_nonneg _) hε0; linarith
      have h2η : 2 * η_Q = (6 / c_beta) * c_Q * (egloEClock p n k.1) ^ ((6 : ℝ) / 5) := by dsimp [η_Q]; ring
      dsimp only [errPick]; linarith [abs_add_le ((r_area - 1) * r_open) (r_open - 1)]
    have hu1NN : 0 ≤ u1 := unifiedStageCellVelGen_nonneg _ _ _ _ _
    have hMain : |pickC1 * qHat1 - u1 / ((n : ℝ) ^ 2)| ≤ (u1 / ((n : ℝ) ^ 2)) * errPick := by
      rw [hProdId, abs_mul, abs_of_nonneg (div_nonneg hu1NN (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left hSplit (div_nonneg hu1NN (sq_nonneg _))
    refine ⟨hMain, ?_⟩
    have hPickHi : pickC1 * qHat1 ≤ (1 + errPick) * (u1 / ((n : ℝ) ^ 2)) := by
      have := (abs_le.mp hMain).2; linarith
    have hqHatGe : c_beta * qSl1 ≤ qHat1 := mul_le_mul_of_nonneg_right hBeta1 hqSl1Pos.le
    have hPickNN : 0 ≤ pickC1 := by
      dsimp only [pickC1]; rw [if_pos hAct]
      exact div_nonneg (spec.hp0 k.1 c₁ hAct) hQ1Pos.le
    have hMul1 : pickC1 * (c_beta * qSl1) ≤ (1 + errPick) * (u1 / ((n : ℝ) ^ 2)) :=
      le_trans (mul_le_mul_of_nonneg_left hqHatGe hPickNN) hPickHi
    have hDiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMul1 hnPos.le) hcBetaPos.le
    calc pickC1 * ((n : ℝ) * qSl1) = (n : ℝ) * (pickC1 * (c_beta * qSl1)) / c_beta := by field_simp [hcBetaPos.ne']
      _ ≤ (n : ℝ) * ((1 + errPick) * (u1 / ((n : ℝ) ^ 2))) / c_beta := hDiv
      _ = (1 + errPick) * (u1 / ((n : ℝ) * c_beta)) := by field_simp [hnPos.ne', hcBetaPos.ne']
  · intro hNotAct hc₁Fin
    exact ⟨by dsimp only [pickC1]; rw [if_neg hNotAct],
           unifiedStageCellVelGen_eq_zero_of_not_active _ _ _ p.R0 M_dir (certStageOfStep n k.1) hc₁Fin hC1Area hNotAct⟩

set_option maxHeartbeats 1600000 in
/-- **CREATION ONE-STEP UPPER DRIFT (`conRes_oneStep_create_drift_upper`)**:
    Works for ALL `M ∈ [p.Maux, p.Mstk]` (`E_con^+` AND `sgn = true` of `E_con`)!
    Decomposes `conResGeo r \ F_pl` into disjoint per-midpoint creation sets `F_new j_mid`, proves
    inactive midpoints contribute identically `0`, and bounds active midpoints by
    `pickC * ∑_σ V_{conResUnplace r j_mid σ}(st) + pickC * (m * D * R1_max) * |F_new j_mid|`! -/
theorem conRes_oneStep_create_drift_upper
    (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ}
    (hn8 : 8 ≤ n) (hm : 0 < m_micro)
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_con R1_max : ℝ} (hCcon : 0 ≤ C_con) (hR1NN : 0 ≤ R1_max)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNotRet : ¬ conResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let m := r.freeOpenSlots.card
    let F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
    let indF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
      fun f s => if IsBand3StateValidRes r.template r.isPinnedSlot s f then 1 else 0
    let placedMids : Finset (Fin r.pathLen) := Finset.univ.filter fun j_mid => r.template.midPlaced j_mid = true
    let pickC : PaperRefinedCell p.R0 → ℝ := fun c =>
      if c ∈ spec.A_cur j then spec.pCell j c / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) else 0
    μ.condExp ℱ j (fun ω' => ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
        (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω ≤
      (∑ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        pickC c₀ * (∑ σ : Band1StateSig p.R0,
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st)) +
      (∑ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max) *
          ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
            conResVScale hn M_dir RB2 R_bdy hm D₀ r j)) := by
  intro p hn N spec μ ℱ st D m F_pl indF placedMids pickC
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRet
  have hOpenLive := hRetEx.1; have hBdyLive := hRetEx.2
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  let F_new : Fin r.pathLen → Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n) := fun j_mid =>
    (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ r.template.placedSlots.erase (midSlot j_mid), f i ∈ st.placed) ∧
      f (midSlot j_mid) ∈ st.openSet ∧
      (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
  -- Helper: `indF f st = 0` for all `f ∈ conResGeo r \ F_pl`, and `indF f next = 0` unless `f ∈ ⋃ j_mid ∈ placedMids, F_new j_mid`!
  have hIndStZero : ∀ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl, indF f st = 0 := fun f hf => by
    rcases Finset.mem_sdiff.mp hf with ⟨hfG, hfNot⟩
    dsimp only [indF]; refine if_neg fun hVal => hfNot (Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, fun i hi => ?_⟩)
    · exact hVal.1 i (r.not_isPinnedSlot_of_mem_placedSlots hi) (Finset.mem_filter.mp hi).2
    · exact (hVal.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
  have hFnewSub : ∀ j_mid ∈ placedMids, F_new j_mid ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl := fun j_mid hjM f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, _, hfMidOp, _⟩
    refine Finset.mem_sdiff.mpr ⟨hfG, fun hfPl => ?_⟩
    have hiPl : midSlot j_mid ∈ r.template.placedSlots := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩
    exact Finset.disjoint_left.mp hDisj hfMidOp ((Finset.mem_filter.mp hfPl).2.1 (midSlot j_mid) hiPl)
  have hFnewDisj : Set.PairwiseDisjoint (placedMids : Set (Fin r.pathLen)) F_new := fun j₁ hj₁ j₂ hj₂ hne =>
    Finset.disjoint_left.mpr fun f hf₁ hf₂ => by
      have hi2Pl : midSlot j₂ ∈ r.template.placedSlots.erase (midSlot j₁) := by
        refine Finset.mem_erase.mpr ⟨fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)).symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hj₂).2⟩⟩
      exact Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hf₂).2.2.1 ((Finset.mem_filter.mp hf₁).2.1 (midSlot j₂) hi2Pl)
  have hOutsideZero : ∀ (f : Fin (2 * r.pathLen + 1) → Fin n × Fin n),
      f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl →
      f ∉ placedMids.biUnion F_new →
      ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ∈ st.openSet →
        indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 0 := fun f hf hNotU s hwO => by
    rcases Finset.mem_sdiff.mp hf with ⟨hfG, hfNotPl⟩
    have hInj := (Finset.mem_filter.mp hfG).2.1
    dsimp only [indF]; refine if_neg fun hVal => ?_
    have hAllOp : ∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet := fun i hi => by
      have hO := (hVal.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
      exact stepFromCoins_openSet_subset spec.linePts st s.1 s.2.1 s.2.2 hO
    have hNotAllPl : ¬ ∀ i ∈ r.template.placedSlots, f i ∈ st.placed := fun hPl =>
      hfNotPl (Finset.mem_filter.mpr ⟨hfG, hPl, hAllOp⟩)
    push Not at hNotAllPl
    rcases hNotAllPl with ⟨i₀, hi₀Pl, hfi₀Not⟩
    have hNextPl : f i₀ ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).placed :=
      hVal.1 i₀ (r.not_isPinnedSlot_of_mem_placedSlots hi₀Pl) (Finset.mem_filter.mp hi₀Pl).2
    have hfi₀Eq : f i₀ = s.1 := by
      unfold stepFromCoins at hNextPl; rcases Finset.mem_insert.mp hNextPl with hEq | hIn
      · exact hEq
      · exact absurd hIn hfi₀Not
    have hi₀Odd : i₀.1 % 2 = 1 := by
      have hIsP := (Finset.mem_filter.mp hi₀Pl).2; unfold Band3PathTemplateRes.isPlaced at hIsP
      split_ifs at hIsP with hO; exact hO
    let j_mid : Fin r.pathLen := ⟨i₀.1 / 2, by have := i₀.2; omega⟩
    have hi₀Mid : i₀ = midSlot j_mid := Fin.ext (by dsimp [midSlot, j_mid]; omega)
    have hjM : j_mid ∈ placedMids := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hIsP := (Finset.mem_filter.mp hi₀Pl).2; rw [hi₀Mid, Band3PathTemplateRes.isPlaced_midSlot] at hIsP; exact hIsP
    apply hNotU; refine Finset.mem_biUnion.mpr ⟨j_mid, hjM, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, by rw [← hi₀Mid, hfi₀Eq]; exact hwO, hAllOp⟩⟩
    rcases Finset.mem_erase.mp hi with ⟨hiNe, hiPl⟩
    have hN := hVal.1 i (r.not_isPinnedSlot_of_mem_placedSlots hiPl) (Finset.mem_filter.mp hiPl).2
    unfold stepFromCoins at hN
    rcases Finset.mem_insert.mp hN with hEq | hIn
    · exact absurd (hInj (hEq.trans hfi₀Eq.symm)) (by rwa [← hi₀Mid] at hiNe)
    · exact hIn
  -- Rewrite LHS as `∑ j_mid ∈ placedMids, ∑ f ∈ F_new j_mid, E[indF f next | ℱ_j]`!
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
    (fun s => ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl, (indF f s - indF f st)) ω hFib hNotAb hNonempty]
  have hRewrite : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
          (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st)) =
      ∑ j_mid ∈ placedMids, ∑ f ∈ F_new j_mid,
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := by
    have h1 : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        oneStepWeight spec j st s * ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
          (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st) =
        ∑ f ∈ placedMids.biUnion F_new, oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := fun s => by
      by_cases hwO : s.1 ∈ st.openSet
      · rw [Finset.mul_sum]
        have hSubEq : (∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
              oneStepWeight spec j st s * (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st)) =
            ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
              oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) :=
          Finset.sum_congr rfl fun f hf => by rw [hIndStZero f hf, sub_zero]
        rw [hSubEq]; symm
        refine Finset.sum_subset (Finset.biUnion_subset.mpr hFnewSub) fun f hf hNot => ?_
        rw [hOutsideZero f hf hNot s hwO, mul_zero]
      · have hW0 : oneStepWeight spec j st s = 0 := by
          unfold oneStepWeight oneStepPickProb
          have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then
              spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
          rw [hP0, zero_mul, zero_mul]
        simp [hW0]
    simp_rw [h1]; rw [Finset.sum_comm, Finset.sum_biUnion hFnewDisj]
  rw [hRewrite, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j_mid hjM => ?_
  set i₀ := midSlot j_mid
  set c₀ := band3RegionResCell (r.template.region i₀)
  have hPlJ : r.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
  have hi₀NP : ¬ r.isPinnedSlot i₀ := by
    have hP : i₀ ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ⟩
    exact (r.not_isPinnedSlot_of_mem_placedSlots hP)
  by_cases hAct : c₀ ∈ spec.A_cur j
  · -- Active midpoint cell `c₀ ∈ spec.A_cur j`!
    have hPropC0 := paperRefinedCell_active_properties hj hAct
    have hPickNN : 0 ≤ pickC c₀ := by
      dsimp only [pickC]; rw [if_pos hAct]; exact div_nonneg (spec.hp0 j c₀ hAct) (Nat.cast_nonneg _)
    -- Per-`f` bound on `F_new j_mid`!
    let sigMatch : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop :=
      fun f => ∀ i ∈ r.freeOpenSlots, siteStateSig st (f i) = r.template.sig i
    have hPerF : ∀ f ∈ F_new j_mid,
        (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) ≤
        pickC c₀ * (if sigMatch f then (1 : ℝ) else 0) + pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max) := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfG, _, hMidOp, hAllOp⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, hR0P, _, _⟩
      set w := f i₀
      have hwCell : w ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀ :=
        Finset.mem_inter.mpr ⟨hMidOp, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hReg i₀ hi₀NP)⟩
      have hPickEq : realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) ({w} : Finset _) = pickC c₀ := by
        rw [← oneStepPickProb_sum_subset]
        have hS : (∑ x : Fin n × Fin n, if x ∈ ({w} : Finset _) then oneStepPickProb spec j st x else 0) =
            oneStepPickProb spec j st w := by simp
        rw [hS, oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c₀ w hwCell]
      have hNeedW : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ≠ w →
          indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 0 := fun s hne => by
        dsimp only [indF]; refine if_neg fun hVal => ?_
        have hP := hVal.1 i₀ hi₀NP (by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ)
        unfold stepFromCoins at hP
        rcases Finset.mem_insert.mp hP with hEq | hIn
        · exact hne hEq.symm
        · exact Finset.disjoint_left.mp hDisj hMidOp hIn
      by_cases hSM : sigMatch f
      · rw [if_pos hSM]
        have h1 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) ≤
            ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              if s.1 ∈ ({w} : Finset _) then oneStepWeight spec j st s else 0 := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hsw : s.1 = w
          · rw [if_pos (Finset.mem_singleton.mpr hsw)]
            have hI1 : indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) ≤ 1 := by dsimp [indF]; split_ifs <;> norm_num
            nlinarith [oneStepWeight_nonneg spec j st s]
          · rw [hNeedW s hsw, mul_zero, if_neg (fun h => hsw (Finset.mem_singleton.mp h))]
        rw [oneStepWeight_realHit, hPickEq] at h1
        have hNN : 0 ≤ pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max) := by positivity
        linarith
      · rw [if_neg hSM, mul_zero, zero_add]
        -- Since `¬ sigMatch f`, some `(i₁, d₁)` has `siteStateSig st (f i₁) d₁ ≠ r.template.sig i₁ d₁`!
        -- For `indF f next = 1` with `s.1 = w`, we MUST have `s.2.1 (band1LineOfPtDir d₁ (f i₁)) = true`!
        have hEx : ∃ i ∈ r.freeOpenSlots, ∃ d : PaperBand1DirIdx p.R0, siteStateSig st (f i) d ≠ r.template.sig i d := by
          unfold sigMatch at hSM; push Not at hSM
          rcases hSM with ⟨i, hi, hne⟩
          have : ∃ d, siteStateSig st (f i) d ≠ r.template.sig i d := by
            by_contra hAll; push Not at hAll; exact hne (funext hAll)
          rcases this with ⟨d, hd⟩; exact ⟨i, hi, d, hd⟩
        rcases hEx with ⟨i₁, hi₁, d₁, hd₁⟩
        have hi₁NP : ¬ r.isPinnedSlot i₁ := (Finset.mem_filter.mp hi₁).2
        have hi₁Ne : i₁ ≠ i₀ := fun h => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
          rw [h, Band3PathTemplateRes.isPlaced_midSlot, hPlJ] at this; cases this
        have hWNotLine : w ∉ spec.linePts (band1LineOfPtDir d₁ (f i₁)) := fun hIn => by
          have hLe := bdyLineHeight_le_R0_of_mem_band1Line d₁ (fun h => hi₁Ne (hInj h)) hIn
          have hGt := hR0P i₁ i₀ hi₁Ne (fun h => hi₁NP h.1)
          omega
        have hNeedVirt : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
            indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 1 →
            s.1 ∈ ({w} : Finset _) ∧ s.2.1 (band1LineOfPtDir d₁ (f i₁)) = true := fun s h1 => by
          have hsw : s.1 = w := by by_contra hne; have := hNeedW s hne; linarith
          refine ⟨Finset.mem_singleton.mpr hsw, ?_⟩
          have hVal : IsBand3StateValidRes r.template r.isPinnedSlot (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) f := by
            dsimp [indF] at h1; by_contra hN; rw [if_neg hN] at h1; norm_num at h1
          have hI1 := hVal.2 i₁ hi₁NP (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
          have hSigNext : siteStateSig (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) (f i₁) d₁ = r.template.sig i₁ d₁ :=
            congrFun hI1.2 d₁
          cases hStS : siteStateSig st (f i₁) d₁
          · rw [stepFromCoins_site_sig_eq spec (fun _ => rfl) st hInv1 (hAllOp i₁ hi₁) s.1 s.2.1 s.2.2 d₁ hStS] at hSigNext
            have hT : r.template.sig i₁ d₁ = true := by
              cases hR : r.template.sig i₁ d₁
              · rw [hStS, hR] at hd₁; exact absurd rfl hd₁
              · rfl
            rw [hT] at hSigNext
            rcases of_decide_eq_true_any _ hSigNext with hIn | hV
            · rw [hsw] at hIn; exact absurd hIn hWNotLine
            · exact hV
          · have hNoHit := ((stepFromCoins_site_open_iff spec (fun _ => rfl) (fun _ _ _ h => h.2.2.2.1) st hInv1
              (hAllOp i₁ hi₁) (hsw ▸ hMidOp) s.2.1 s.2.2).mp hI1.1).2.2 d₁ hStS
            have hStay := stepFromCoins_site_sig_stay_true spec.linePts st (f i₁) s.1 s.2.1 s.2.2 d₁ hStS hNoHit
            rw [hStay] at hSigNext; rw [hStS, hSigNext] at hd₁; exact absurd rfl hd₁
        have hLeVirt : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) ≤
            ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              if s.1 ∈ ({w} : Finset _) ∧ s.2.1 (band1LineOfPtDir d₁ (f i₁)) = true then oneStepWeight spec j st s else 0 := by
          refine Finset.sum_le_sum fun s _ => ?_
          dsimp only [indF]; split_ifs with hV hCond
          · linarith
          · exact absurd (hNeedVirt s (by dsimp [indF]; rw [if_pos hV])) hCond
          · rw [mul_zero]; exact oneStepWeight_nonneg spec j st s
          · rw [mul_zero]
        rw [oneStepWeight_realAndVirt, hPickEq] at hLeVirt
        have hPVLe : pVirtOfState spec j st (band1LineOfPtDir d₁ (f i₁)) ≤ R1_max := by
          have hT0 : 0 ≤ spec.targetRate j (band1LineOfPtDir d₁ (f i₁)) :=
            band1BlockTargetRate_nonneg _ _ _ _ _
          exact le_trans (pVirtOfState_le_targetRate spec j st _ hT0) (hR1Le _)
        have h1LeMD : (1 : ℝ) ≤ (m : ℝ) * (D : ℝ) := by
          have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨i₁, hi₁⟩
          have hD1 : 1 ≤ D := Fintype.card_pos_iff.mpr ⟨d₁⟩
          exact_mod_cast Nat.mul_le_mul hm1 hD1
        calc _ ≤ pickC c₀ * pVirtOfState spec j st (band1LineOfPtDir d₁ (f i₁)) := hLeVirt
          _ ≤ pickC c₀ * R1_max := mul_le_mul_of_nonneg_left hPVLe hPickNN
          _ ≤ pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max) := by
              refine mul_le_mul_of_nonneg_left ?_ hPickNN; nlinarith
    -- Sum `sigMatch` over `F_new j_mid` = `∑ σ, conResRawCount (conResUnplace r j_mid σ) st`!
    have hSumMatch : (∑ f ∈ F_new j_mid, if sigMatch f then (1 : ℝ) else 0) =
        ∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st :=
      conRes_Fnew_sum_sigMatch q hn hm st r j_mid hPlJ
    -- Bound `|F_new j_mid|` via `hConSame` summed over all signatures `σ_all`!
    have hFnewCard : (F_new j_mid |>.card : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * C_con *
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j :=
      conRes_Fnew_card_le q (by omega) hm hCcon st hConSame r j_mid hPlJ
        ⟨hPropC0.2.2.1, hPropC0.2.2.2⟩ hOpenLive (by cases r <;> exact hBdyLive)
    calc (∑ f ∈ F_new j_mid, ∑ s, oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2))
        ≤ ∑ f ∈ F_new j_mid, (pickC c₀ * (if sigMatch f then (1 : ℝ) else 0) + pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max)) :=
          Finset.sum_le_sum hPerF
      _ = pickC c₀ * (∑ f ∈ F_new j_mid, if sigMatch f then (1 : ℝ) else 0) +
          (F_new j_mid |>.card : ℝ) * (pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ pickC c₀ * (∑ σ, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st) +
          pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max) *
            ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
              conResVScale hn M_dir RB2 R_bdy hm D₀ r j) := by
          rw [hSumMatch]; linarith [mul_le_mul_of_nonneg_right hFnewCard (by positivity : 0 ≤ pickC c₀ * ((m : ℝ) * (D : ℝ) * R1_max))]
  · -- Inactive midpoint cell `c₀ ∉ spec.A_cur j`: BOTH sides are identically `0`!
    have hPick0 : pickC c₀ = 0 := by dsimp [pickC]; rw [if_neg hAct]
    dsimp only; rw [hPick0]; simp only [zero_mul, add_zero]
    refine le_of_eq (Finset.sum_eq_zero fun f hf => Finset.sum_eq_zero fun s _ => ?_)
    rcases Finset.mem_filter.mp hf with ⟨hfG, _, hMidOp, _⟩
    have hReg := (Finset.mem_filter.mp hfG).2.2.2.1
    by_cases hsw : s.1 = f i₀
    · have hW0 : oneStepWeight spec j st s = 0 := by
        unfold oneStepWeight; rw [hsw]
        have hwCell : f i₀ ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀ :=
          Finset.mem_inter.mpr ⟨hMidOp, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hReg i₀ hi₀NP)⟩
        rw [oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c₀ (f i₀) hwCell, if_neg hAct, zero_mul, zero_mul]
      rw [hW0, zero_mul]
    · have hI0 : indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 0 := by
        dsimp [indF]; refine if_neg fun hVal => ?_
        have hP := hVal.1 i₀ hi₀NP (by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ)
        unfold stepFromCoins at hP; rcases Finset.mem_insert.mp hP with hEq | hIn
        · exact hsw hEq.symm
        · exact Finset.disjoint_left.mp hDisj hMidOp hIn
      rw [hI0, mul_zero]

set_option maxHeartbeats 1600000 in
private lemma conRes_selfGB_card_le
    (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (j + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInvSt : StateInvariant j (pref (Fin.last j)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last j)).openSet (pref (Fin.last j)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (pref (Fin.last j)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (pref (Fin.last j)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (pref (Fin.last j)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.eta1 ⟨j, Nat.lt_succ_of_le hjN⟩ pref)
    (hConAll : ∀ M' : ℕ, certScheduleBaseActual.Maux ≤ M' → M' ≤ certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con j (pref (Fin.last j)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (j_mid : Fin r.pathLen) (hPlJ : r.template.midPlaced j_mid = true)
    (hPropC0 : paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j_mid))) ∧
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region (midSlot j_mid))))
    (hOpenLive : ∀ i ∈ r.freeOpenSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (hBdyLive : match r with
      | .tier0 v z _ => v ∉ (pref (Fin.last j)).placed ∧ z ∉ (pref (Fin.last j)).placed
      | .tier1 L₁ z _ => ((pref (Fin.last j)).placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ (pref (Fin.last j)).placed
      | .tier2 L₁ L₂ _ => ((pref (Fin.last j)).placed ∩ bdyLinePts L₁).card < 2 ∧ ((pref (Fin.last j)).placed ∩ bdyLinePts L₂).card < 2) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let st := pref (Fin.last j)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_same : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_selfGB : ℝ := 200000000 * ((K_ref : ℝ) * C_stk1 * C_same + C_same + C_gbT + 1) * C_w ^ p.Mstk
    let i₀ := midSlot j_mid
    let c₀ := band3RegionResCell (r.template.region i₀)
    let F_new_j := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ r.template.placedSlots.erase i₀, f i ∈ st.placed) ∧ f i₀ ∈ st.openSet ∧
      (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
    (∑ f ∈ F_new_j, if (∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed (f i₀)) then (1 : ℝ) else 0) ≤
      (r.freeOpenSlots.card : ℝ) * C_selfGB * (1 / (RB2 : ℝ)) *
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
  intro p hn st D K_ref C_w C_gbT C_same C_selfGB i₀ c₀ F_new_j
  let isSelfGB : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop :=
    fun f => ∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed (f i₀)
  let P_old' : Finset (Fin r.pathLen) := (Finset.univ.filter fun t => r.template.midPlaced t = true).erase j_mid
  have hP0 := conResUnplace_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r j_mid hPlJ (fun _ => false) j
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCgbT0 : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hCsame0 : 0 ≤ C_same := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
    (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hCself0 : 0 ≤ C_selfGB :=
    mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCstk1) hCsame0) hCsame0) hCgbT0) zero_le_one))
      (pow_nonneg hCw0 _)
  have hPreNN : 0 ≤ C_selfGB * (1 / (RB2 : ℝ)) := mul_nonneg hCself0 (by positivity)
  have hSc0 := conRes_slotWtAt_unplace_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (j := j) hn hm r j_mid
  rw [hP0.2.2.2.2.1] at hSc0
  have hScMul := mul_le_mul_of_nonneg_left hSc0 hPreNN
  rw [← mul_assoc, ← mul_assoc] at hScMul
  have hSub : F_new_j.filter isSelfGB ⊆ r.freeOpenSlots.biUnion fun i' =>
      (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
        (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old' i (f i)) ∧
        f i' ∈ geometricBlocked st.placed (f i₀) := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfN, i', hi', hGB⟩
    rcases Finset.mem_filter.mp hfN with ⟨hfG, hfPl, hMidO, hfOp⟩
    refine Finset.mem_biUnion.mpr ⟨i', hi', Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hGB⟩⟩
    unfold IsSlotActiveAt; by_cases hPl : ∃ t ∈ P_old', i = midSlot t
    · rw [if_pos hPl]; rcases hPl with ⟨t, ht, rfl⟩
      have htNe : t ≠ j_mid := Finset.ne_of_mem_erase ht
      have htPl : r.template.midPlaced t = true := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2
      exact hfPl (midSlot t) (Finset.mem_erase.mpr ⟨fun h => htNe (Fin.ext (by have := congrArg Fin.val h; dsimp [i₀, midSlot] at this; omega)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact htPl⟩⟩)
    · rw [if_neg hPl]
      by_cases hEq : i = i₀
      · rw [hEq]; exact hMidO
      · refine hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
        unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
        · by_contra hT; push Not at hT
          have hEqT : r.template.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩ = true := Bool.eq_true_of_not_eq_false hT
          have hNeJ : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r.pathLen) ≠ j_mid := fun h => hEq (Fin.ext (by have := congrArg Fin.val h; dsimp [i₀, midSlot] at this ⊢; omega))
          exact hPl ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_erase.mpr ⟨hNeJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqT⟩⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        · rfl
  have hLiveAll : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ t ∈ P_old', i = midSlot t) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi hNP => by
    by_cases hEq : i = i₀
    · rw [hEq]; exact hPropC0
    · refine hOpenLive i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
      unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
      · by_contra hT; push Not at hT
        have hEqT : r.template.midPlaced ⟨i.1 / 2, by have := i.2; omega⟩ = true := Bool.eq_true_of_not_eq_false hT
        have hNeJ : (⟨i.1 / 2, by have := i.2; omega⟩ : Fin r.pathLen) ≠ j_mid := fun h => hEq (Fin.ext (by have := congrArg Fin.val h; dsimp [i₀, midSlot] at this ⊢; omega))
        exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_erase.mpr ⟨hNeJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqT⟩⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      · rfl
  have hEachI : ∀ i' ∈ r.freeOpenSlots,
      (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old' i (f i)) ∧
          f i' ∈ geometricBlocked st.placed (f i₀)).card : ℝ) ≤
      C_selfGB * (1 / (RB2 : ℝ)) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
        conResVScale hn M_dir RB2 R_bdy hm D₀ r j := fun i' hi' => by
    have hi'Ne : i' ≠ i₀ := fun h => hP0.2.2.2.1 (by dsimp only [i₀] at h; rwa [← h])
    have hi'Open : ¬ ∃ t ∈ P_old', i' = midSlot t := by
      rintro ⟨t, ht, rfl⟩
      have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2
      rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2] at hF; cases hF
    have hi'Free : i' ∈ conFreeSlots r ∅ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2, fun _ h => (Finset.notMem_empty _ h).elim⟩
    have hB := card_conBase_selfGeomBlocked_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi hMLo hMHi
      hCstk1 hCcon hjN hInvSt hDisj hHS hStk1 hPreExt hNotHaz hConAll hQSlLo hMomMicro hMomBdy r hrLen (by cases r <;> exact hBdyLive) P_old'
      j_mid (Finset.notMem_erase _ _) i' hi'Free hi'Open hi'Ne hLiveAll
    exact le_trans hB hScMul
  have hSumGB : (∑ f ∈ F_new_j, if isSelfGB f then (1 : ℝ) else 0) = ((F_new_j.filter isSelfGB).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (∑ f ∈ F_new_j, if isSelfGB f then (1 : ℝ) else 0) ≤ _
  rw [hSumGB]
  calc ((F_new_j.filter isSelfGB).card : ℝ)
      ≤ ∑ i' ∈ r.freeOpenSlots, (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old' i (f i)) ∧
          f i' ∈ geometricBlocked st.placed (f i₀)).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    _ ≤ ∑ _i' ∈ r.freeOpenSlots, (C_selfGB * (1 / (RB2 : ℝ)) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) :=
        Finset.sum_le_sum hEachI
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; simp only [mul_assoc]

set_option maxHeartbeats 2400000 in
/-- **CREATION ONE-STEP LOWER DRIFT (`conRes_oneStep_create_drift_lower`)**:
    At `M = p.Mstk` (`sgn = false` of `E_con`), lower-bounds the creation conditional expectation by
    `∑ j_mid, pickC * ∑_σ V_{conResUnplace r j_mid σ}(st)` minus the `O((ln n)/n^2 + 1/(n * RB2)) * vScale`
    thinning, virtual-Band-1, and self-geometric-blocking (`card_conBase_selfGeomBlocked_le`) error! -/
theorem conRes_oneStep_create_drift_lower
    (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_con R1_max P_thin_max : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con) (hR1NN : 0 ≤ R1_max) (hPthinNN : 0 ≤ P_thin_max)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hThinLe : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      pThinOfState (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
        j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u ≤ P_thin_max)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.eta1
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hConAll : ∀ M' : ℕ, certScheduleBaseActual.Maux ≤ M' → M' ≤ certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hrLen : 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hNotRet : ¬ conResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_same : ℝ := (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_selfGB : ℝ := 200000000 * ((K_ref : ℝ) * C_stk1 * C_same + C_same + C_gbT + 1) * C_w ^ p.Mstk
    let m := r.freeOpenSlots.card
    let F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
    let indF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
      fun f s => if IsBand3StateValidRes r.template r.isPinnedSlot s f then 1 else 0
    let placedMids : Finset (Fin r.pathLen) := Finset.univ.filter fun j_mid => r.template.midPlaced j_mid = true
    let pickC : PaperRefinedCell p.R0 → ℝ := fun c =>
      if c ∈ spec.A_cur j then spec.pCell j c / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) else 0
    (∑ j_mid ∈ placedMids,
      let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
      pickC c₀ * (∑ σ : Band1StateSig p.R0,
        conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st)) -
    (∑ j_mid ∈ placedMids,
      let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
      pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con) +
        (m : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) *
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) ≤
    μ.condExp ℱ j (fun ω' => ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
        (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω := by
  intro p hn N spec μ ℱ st D K_ref C_w C_gbT C_same C_selfGB m F_pl indF placedMids pickC
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRet
  have hOpenLive := hRetEx.1; have hBdyLive := hRetEx.2
  have hConSame := hConAll M hMLo hMHi
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  let F_new : Fin r.pathLen → Finset (Fin (2 * r.pathLen + 1) → Fin n × Fin n) := fun j_mid =>
    (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ r.template.placedSlots.erase (midSlot j_mid), f i ∈ st.placed) ∧
      f (midSlot j_mid) ∈ st.openSet ∧
      (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
  have hIndStZero : ∀ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl, indF f st = 0 := fun f hf => by
    rcases Finset.mem_sdiff.mp hf with ⟨hfG, hfNot⟩
    dsimp only [indF]; refine if_neg fun hVal => hfNot (Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, fun i hi => ?_⟩)
    · exact hVal.1 i (r.not_isPinnedSlot_of_mem_placedSlots hi) (Finset.mem_filter.mp hi).2
    · exact (hVal.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
  have hFnewSub : ∀ j_mid ∈ placedMids, F_new j_mid ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl := fun j_mid hjM f hf => by
    rcases Finset.mem_filter.mp hf with ⟨hfG, _, hfMidOp, _⟩
    refine Finset.mem_sdiff.mpr ⟨hfG, fun hfPl => ?_⟩
    have hiPl : midSlot j_mid ∈ r.template.placedSlots := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩
    exact Finset.disjoint_left.mp hDisj hfMidOp ((Finset.mem_filter.mp hfPl).2.1 (midSlot j_mid) hiPl)
  have hFnewDisj : Set.PairwiseDisjoint (placedMids : Set (Fin r.pathLen)) F_new := fun j₁ hj₁ j₂ hj₂ hne =>
    Finset.disjoint_left.mpr fun f hf₁ hf₂ => by
      have hi2Pl : midSlot j₂ ∈ r.template.placedSlots.erase (midSlot j₁) := Finset.mem_erase.mpr
        ⟨fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [midSlot] at this; omega)).symm,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hj₂).2⟩⟩
      exact Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hf₂).2.2.1 ((Finset.mem_filter.mp hf₁).2.1 (midSlot j₂) hi2Pl)
  rw [fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
    (fun s => ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl, (indF f s - indF f st)) ω hFib hNotAb hNonempty]
  -- Drop non-`F_new` terms using nonnegativity of `indF f next`!
  have hDrop : ∑ j_mid ∈ placedMids, ∑ f ∈ F_new j_mid,
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) ≤
      ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
          (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st) := by
    have hSwap : (∑ j_mid ∈ placedMids, ∑ f ∈ F_new j_mid,
          ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
            oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) =
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
          ∑ f ∈ placedMids.biUnion F_new, indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_biUnion hFnewDisj]
    rw [hSwap]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (oneStepWeight_nonneg spec j st s)
    calc ∑ f ∈ placedMids.biUnion F_new, indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
        = ∑ f ∈ placedMids.biUnion F_new, (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st) :=
          Finset.sum_congr rfl fun f hf => by rw [hIndStZero f (Finset.biUnion_subset.mpr hFnewSub hf), sub_zero]
      _ ≤ ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
            (indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - indF f st) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hFnewSub) fun f hf _ => by
            rw [hIndStZero f hf, sub_zero]; dsimp [indF]; split_ifs <;> norm_num
  refine le_trans ?_ hDrop
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j_mid hjM => ?_
  set i₀ := midSlot j_mid
  set c₀ := band3RegionResCell (r.template.region i₀)
  have hPlJ : r.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
  have hi₀NP : ¬ r.isPinnedSlot i₀ := by
    have hP : i₀ ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ⟩
    exact (r.not_isPinnedSlot_of_mem_placedSlots hP)
  by_cases hAct : c₀ ∈ spec.A_cur j
  · have hPropC0 := paperRefinedCell_active_properties hj hAct
    have hPickNN : 0 ≤ pickC c₀ := by
      dsimp only [pickC]; rw [if_pos hAct]; exact div_nonneg (spec.hp0 j c₀ hAct) (Nat.cast_nonneg _)
    let sigMatch : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop :=
      fun f => ∀ i ∈ r.freeOpenSlots, siteStateSig st (f i) = r.template.sig i
    let isSelfGB : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → Prop :=
      fun f => ∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed (f i₀)
    -- Per-`f` lower bound on `F_new j_mid`:
    have hPerF : ∀ f ∈ F_new j_mid,
        pickC c₀ * (if sigMatch f then (1 : ℝ) else 0) -
        pickC c₀ * (if isSelfGB f then (1 : ℝ) else 0) -
        pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)) ≤
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := fun f hf => by
      have hSumNN : 0 ≤ ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) :=
        Finset.sum_nonneg fun s _ => mul_nonneg (oneStepWeight_nonneg spec j st s) (by dsimp [indF]; split_ifs <;> norm_num)
      by_cases hSM : sigMatch f
      · by_cases hGB : isSelfGB f
        · rw [if_pos hSM, if_pos hGB]; nlinarith [show 0 ≤ pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)) by positivity]
        · rw [if_pos hSM, if_neg hGB, mul_one, mul_zero, sub_zero]
          rcases Finset.mem_filter.mp hf with ⟨hfG, hPlF, hMidOp, hAllOp⟩
          rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hReg, hR0P, _, _⟩
          set w := f i₀
          have hwCell : w ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀ :=
            Finset.mem_inter.mpr ⟨hMidOp, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ (hReg i₀ hi₀NP)⟩
          have hPickEq : realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) ({w} : Finset _) = pickC c₀ := by
            rw [← oneStepPickProb_sum_subset]
            have hS : (∑ x : Fin n × Fin n, if x ∈ ({w} : Finset _) then oneStepPickProb spec j st x else 0) =
                oneStepPickProb spec j st w := by simp
            rw [hS, oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c₀ w hwCell]
          -- When `s.1 = w`, if NO open slot `i` is thinned (`s.2.2 (f i) = true`) and NO Band-1 line `band1LineOfPtDir d (f i)` is hit virtually (`s.2.1 l = true`), then `indF f next = 1`!
          have hGoodImplies1 : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 = w →
              (∀ i ∈ r.freeOpenSlots, s.2.2 (f i) = false ∧ ∀ d : PaperBand1DirIdx p.R0, s.2.1 (band1LineOfPtDir d (f i)) = false) →
              indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) = 1 := fun s hsw hNoBad => by
            dsimp only [indF]; rw [if_pos]; constructor
            · intro i _ hPlI
              have hiM : i ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPlI⟩
              unfold stepFromCoins; rw [hsw]
              by_cases hiEq : i = i₀
              · rw [hiEq]; exact Finset.mem_insert_self w st.placed
              · exact Finset.mem_insert_of_mem (hPlF i (Finset.mem_erase.mpr ⟨hiEq, hiM⟩))
            · intro i hiNP hiOp
              have hiM : i ∈ r.freeOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiOp⟩, hiNP⟩
              have hiNe : i ≠ i₀ := fun h => by rw [h, Band3PathTemplateRes.isPlaced_midSlot, hPlJ] at hiOp; cases hiOp
              have hNoB23 : w ∉ band23KillerSet spec st (f i) := fun hIn => by
                have hSub := (Finset.mem_inter.mp (band23KillerSet_subset_open_geomBlocked_gen spec (fun _ _ _ h => h.2.2.2.1) st (f i) hIn)).2
                apply hGB; refine ⟨i, hiM, ?_⟩
                rcases (Finset.mem_filter.mp hSub).2 with hEq | ⟨p₀, hpPl, hCol⟩
                · exact absurd (hInj hEq.symm) hiNe
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
              have hNoLine : ∀ d : PaperBand1DirIdx p.R0,
                  ¬ (s.1 ∈ spec.linePts (band1LineOfPtDir d (f i)) ∨ s.2.1 (band1LineOfPtDir d (f i)) = true) := fun d => by
                rw [hsw]; rintro (hIn | hV)
                · have hLe := bdyLineHeight_le_R0_of_mem_band1Line d (fun h => hiNe (hInj h)) hIn
                  have hGt := hR0P i i₀ hiNe (fun h => hiNP h.1); omega
                · rw [(hNoBad i hiM).2 d] at hV; cases hV
              have hOpenNext : f i ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).openSet :=
                (stepFromCoins_site_open_iff spec (fun _ => rfl) (fun _ _ _ h => h.2.2.2.1) st hInv1
                  (hAllOp i hiM) (hsw ▸ hMidOp) s.2.1 s.2.2).mpr
                  ⟨hsw ▸ hNoB23, (hNoBad i hiM).1, fun d _ => hNoLine d⟩
              refine ⟨hOpenNext, funext fun d => ?_⟩
              rw [← hSM i hiM]
              cases hS : siteStateSig st (f i) d
              · rw [stepFromCoins_site_sig_eq spec (fun _ => rfl) st hInv1 (hAllOp i hiM) s.1 s.2.1 s.2.2 d hS,
                    decide_eq_false (hNoLine d)]
              · exact stepFromCoins_site_sig_stay_true spec.linePts st (f i) s.1 s.2.1 s.2.2 d hS (hNoLine d)
          -- Pointwise inequality for every `s`:
          have hPt : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              (if s.1 ∈ ({w} : Finset _) then oneStepWeight spec j st s else 0) -
              (∑ i ∈ r.freeOpenSlots,
                ((if s.1 ∈ ({w} : Finset _) ∧ s.2.2 (f i) = true then oneStepWeight spec j st s else 0) +
                 ∑ d : PaperBand1DirIdx p.R0,
                   if s.1 ∈ ({w} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i)) = true then oneStepWeight spec j st s else 0)) ≤
              oneStepWeight spec j st s * indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := fun s => by
            have hW0 := oneStepWeight_nonneg spec j st s
            have hIndNN : 0 ≤ indF f (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) := by dsimp [indF]; split_ifs <;> norm_num
            by_cases hsw : s.1 = w
            · rw [if_pos (Finset.mem_singleton.mpr hsw)]
              by_cases hAllGood : ∀ i ∈ r.freeOpenSlots, s.2.2 (f i) = false ∧ ∀ d : PaperBand1DirIdx p.R0, s.2.1 (band1LineOfPtDir d (f i)) = false
              · rw [hGoodImplies1 s hsw hAllGood, mul_one]
                have hBadNN : 0 ≤ ∑ i ∈ r.freeOpenSlots,
                    ((if s.1 ∈ ({w} : Finset _) ∧ s.2.2 (f i) = true then oneStepWeight spec j st s else 0) +
                     ∑ d : PaperBand1DirIdx p.R0,
                       if s.1 ∈ ({w} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i)) = true then oneStepWeight spec j st s else 0) :=
                  Finset.sum_nonneg fun _ _ => add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)
                linarith
              · push Not at hAllGood
                have hBadGe : oneStepWeight spec j st s ≤ ∑ i ∈ r.freeOpenSlots,
                    ((if s.1 ∈ ({w} : Finset _) ∧ s.2.2 (f i) = true then oneStepWeight spec j st s else 0) +
                     ∑ d : PaperBand1DirIdx p.R0,
                       if s.1 ∈ ({w} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i)) = true then oneStepWeight spec j st s else 0) := by
                  rcases hAllGood with ⟨i, hi, hBadI⟩
                  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith)) hi)
                  by_cases hT : s.2.2 (f i) = true
                  · rw [if_pos ⟨Finset.mem_singleton.mpr hsw, hT⟩]
                    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (PaperBand1DirIdx p.R0))) fun d _ => (by split_ifs <;> linarith : 0 ≤ if s.1 ∈ ({w} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i)) = true then oneStepWeight spec j st s else 0)]
                  · have hF : s.2.2 (f i) = false := Bool.eq_false_iff.mpr hT
                    rcases hBadI hF with ⟨d, hd⟩
                    have hVT : s.2.1 (band1LineOfPtDir d (f i)) = true := Bool.eq_true_of_not_eq_false hd
                    have hDGe : oneStepWeight spec j st s ≤ ∑ d' : PaperBand1DirIdx p.R0,
                        if s.1 ∈ ({w} : Finset _) ∧ s.2.1 (band1LineOfPtDir d' (f i)) = true then oneStepWeight spec j st s else 0 := by
                      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> linarith) (Finset.mem_univ d))
                      rw [if_pos ⟨Finset.mem_singleton.mpr hsw, hVT⟩]
                    linarith [show 0 ≤ if s.1 ∈ ({w} : Finset _) ∧ s.2.2 (f i) = true then oneStepWeight spec j st s else 0 by split_ifs <;> linarith]
                nlinarith
            · have hNotM : s.1 ∉ ({w} : Finset _) := fun h => hsw (Finset.mem_singleton.mp h)
              simp only [hNotM, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, sub_self]
              exact mul_nonneg hW0 hIndNN
          have hSumPt := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hPt s
          rw [Finset.sum_sub_distrib, oneStepWeight_realHit, hPickEq, Finset.sum_comm] at hSumPt
          have hBadBound : (∑ i ∈ r.freeOpenSlots, ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
                ((if s.1 ∈ ({w} : Finset _) ∧ s.2.2 (f i) = true then oneStepWeight spec j st s else 0) +
                 ∑ d : PaperBand1DirIdx p.R0,
                   if s.1 ∈ ({w} : Finset _) ∧ s.2.1 (band1LineOfPtDir d (f i)) = true then oneStepWeight spec j st s else 0)) ≤
              pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)) := by
            calc _ = ∑ i ∈ r.freeOpenSlots,
                    (pickC c₀ * pThinOfState spec j st (f i) +
                     ∑ d : PaperBand1DirIdx p.R0, pickC c₀ * pVirtOfState spec j st (band1LineOfPtDir d (f i))) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_add_distrib, oneStepWeight_realAndThin, hPickEq, Finset.sum_comm]
                  congr 1; refine Finset.sum_congr rfl fun d _ => ?_
                  rw [oneStepWeight_realAndVirt, hPickEq]
              _ ≤ ∑ _i ∈ r.freeOpenSlots, (pickC c₀ * P_thin_max + (D : ℝ) * (pickC c₀ * R1_max)) := by
                  refine Finset.sum_le_sum fun i hi => add_le_add (mul_le_mul_of_nonneg_left (hThinLe (f i) (hAllOp i hi)) hPickNN) ?_
                  calc _ ≤ ∑ _d : PaperBand1DirIdx p.R0, (pickC c₀ * R1_max) := Finset.sum_le_sum fun d _ =>
                          mul_le_mul_of_nonneg_left (le_trans (pVirtOfState_le_targetRate spec j st _ (band1BlockTargetRate_nonneg _ _ _ _ _)) (hR1Le _)) hPickNN
                    _ = (D : ℝ) * (pickC c₀ * R1_max) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              _ = (m : ℝ) * (pickC c₀ * P_thin_max + (D : ℝ) * (pickC c₀ * R1_max)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)) := by ring
          linarith
      · rw [if_neg hSM, mul_zero]
        have hNN1 : 0 ≤ pickC c₀ * (if isSelfGB f then (1 : ℝ) else 0) := by split_ifs <;> positivity
        have hNN2 : 0 ≤ pickC c₀ * ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max)) := by positivity
        linarith
    -- Same `hSumMatch` and `hFnewCard` identities as in `_upper` + `card_conBase_selfGeomBlocked_le` for `isSelfGB`!
    have hSumMatch : (∑ f ∈ F_new j_mid, if sigMatch f then (1 : ℝ) else 0) =
        ∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st :=
      conRes_Fnew_sum_sigMatch q hn hm st r j_mid hPlJ
    let r0 := conResUnplace r j_mid (fun _ => false)
    have hP0 := conResUnplace_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r j_mid hPlJ (fun _ => false) j
    have hFnewCard : (F_new j_mid |>.card : ℝ) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) * C_con *
        ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
      have hBase := conRes_Fnew_card_le q (by omega) hm hCcon st hConSame r j_mid hPlJ
        ⟨hPropC0.2.2.1, hPropC0.2.2.2⟩ hOpenLive (by cases r <;> exact hBdyLive)
      have hPow : (2 : ℝ) ^ (D * (2 * M + 1)) ≤ (2 : ℝ) ^ (D * (2 * p.Mstk + 1)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by dsimp [p]; omega))
      have hRest0 : 0 ≤ C_con * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j :=
        mul_nonneg (mul_nonneg hCcon (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)) (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j).le
      have hM := mul_le_mul_of_nonneg_right hPow hRest0
      linarith
    have hSelfGBCard : (∑ f ∈ F_new j_mid, if isSelfGB f then (1 : ℝ) else 0) ≤
        (m : ℝ) * C_selfGB * (1 / (RB2 : ℝ)) * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
          conResVScale hn M_dir RB2 R_bdy hm D₀ r j :=
      conRes_selfGB_card_le q hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi hMLo hMHi
        hCstk1 hCcon hj.le (pref := pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
        hInvSt hDisj hHS hStk1 hPreExt hNotHaz hConAll hQSlLo hMomMicro hMomBdy
        r hrLen j_mid hPlJ ⟨hPropC0.2.2.1, hPropC0.2.2.2⟩ hOpenLive (by cases r <;> exact hBdyLive)
    -- Combine `hPerF` summed over `F_new j_mid`!
    have hSumPer := Finset.sum_le_sum hPerF
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hSumMatch, Finset.sum_const, nsmul_eq_mul] at hSumPer
    have hT1 := mul_le_mul_of_nonneg_left hSelfGBCard hPickNN
    have hT2 := mul_le_mul_of_nonneg_right hFnewCard
      (mul_nonneg hPickNN (mul_nonneg (Nat.cast_nonneg m) (add_nonneg (mul_nonneg (Nat.cast_nonneg D) hR1NN) hPthinNN)))
    have hComb : ∀ a b c d e f : ℝ, a * (b * c + d) * e * f = a * (d * e * f) + (c * e * f) * (a * b) :=
      fun _ _ _ _ _ _ => by ring
    dsimp only; rw [hComb]
    linarith
  · -- Inactive midpoint cell `c₀ ∉ spec.A_cur j`: LHS = 0 ≤ RHS!
    have hPick0 : pickC c₀ = 0 := by dsimp [pickC]; rw [if_neg hAct]
    dsimp only; rw [hPick0]; simp only [zero_mul, sub_self]
    exact Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (oneStepWeight_nonneg spec j st s) (by dsimp [indF]; split_ifs <;> norm_num)

/-! #### 4e. Retirement Shift & Master Supermartingale Drift Theorem (`condExp_conResPostZProc_le_zero`) -/

/-- If any placed slot of `r` has a non-live cell, then `conResRawCount r (ω k) = 0` and `conResVRef r k = 0`
    deterministically on every positive-probability trajectory! -/
theorem conResRawCount_eq_zero_of_not_placedLive
    {n M_dir RB2 R_bdy m_micro D₀ M k : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (hk : k ≤ Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNotLive : ∃ i ∈ r.template.placedSlots,
      ¬ paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r (ω ⟨k, Nat.lt_succ_of_le hk⟩) = 0 ∧
    conResVRef hn M_dir RB2 R_bdy hm D₀ r k = 0 := by
  let p := certScheduleBaseActual
  let N := Nat.floor (certMass * (n : ℝ))
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  rcases hNotLive with ⟨i₀, hi₀Pl, hi₀NL⟩
  set c₀ := band3RegionResCell (r.template.region i₀)
  have hInitEq : ω 0 = initFullState n (PaperBand1LineIdx n p.R0) := by
    by_contra hNe
    have h0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N).prob ω = 0 := by
      unfold markovPathSpace pathWeight; dsimp only; rw [if_neg hNe, zero_mul]
    linarith
  have hStepPos : ∀ m (hmLt : m < N),
      0 < fullThreeBandTrans spec m (ω ⟨m, Nat.lt_succ_of_lt hmLt⟩) (ω ⟨m + 1, Nat.succ_lt_succ hmLt⟩) := fun m hmLt => by
    by_contra hLe
    have h0 : fullThreeBandTrans spec m (ω ⟨m, Nat.lt_succ_of_lt hmLt⟩) (ω ⟨m + 1, Nat.succ_lt_succ hmLt⟩) = 0 :=
      le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg m _ _)
    have hP0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω i.castSucc) (ω i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨m, hmLt⟩ : Fin N)) h0
    have hProb0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N).prob ω = 0 := by
      unfold markovPathSpace pathWeight fullThreeBandKernel; dsimp only; rw [hP0, mul_zero]
    linarith
  have hNoPl : ∀ (m : ℕ) (hmN : m ≤ N) (u : Fin n × Fin n),
      u ∈ (ω ⟨m, Nat.lt_succ_of_le hmN⟩).placed → u ∉ paperRefinedCellPts hn p.R0 M_dir c₀ := by
    intro m
    induction m with
    | zero =>
      intro _ u hu; rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le N)⟩ : Fin (N + 1)) = 0 from rfl, hInitEq] at hu
      exact (Finset.notMem_empty u hu).elim
    | succ m ih =>
      intro hmN u hu
      have hmLt : m < N := Nat.lt_of_succ_le hmN
      have hPosM := hStepPos m hmLt
      set st := ω ⟨m, Nat.lt_succ_of_lt hmLt⟩
      set st' := ω ⟨m + 1, Nat.lt_succ_of_le hmN⟩
      by_cases hAb : st.aborted = true
      · unfold fullThreeBandTrans at hPosM; rw [if_pos hAb] at hPosM
        by_cases hEq : st' = st
        · rw [hEq] at hu; exact ih hmLt.le u hu
        · rw [if_neg hEq] at hPosM; exact absurd hPosM (lt_irrefl 0)
      · by_cases hEqAb : st' = { placed := st.placed, openSet := st.openSet, lineState := st.lineState, aborted := true }
        · rw [hEqAb] at hu; exact ih hmLt.le u hu
        · have hEx : ∃ c ∈ spec.A_cur m, ∃ w ∈ st.openSet ∩ spec.cellPts c, st'.placed = insert w st.placed := by
            by_contra hNo; push Not at hNo
            have hZero : fullThreeBandTrans spec m st st' = 0 := by
              unfold fullThreeBandTrans; rw [if_neg hAb]
              refine Finset.sum_eq_zero fun c hc => mul_eq_zero_of_right _ ?_
              dsimp only
              by_cases hVc : (st.openSet ∩ spec.cellPts c).card = 0
              · rw [if_pos hVc, if_neg hEqAb]
              · rw [if_neg hVc]
                refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun v _ =>
                  mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ (if_neg fun hEq => hNo c hc w hw (by rw [hEq]; rfl))))
            linarith
          rcases hEx with ⟨c, hcAct, w, hwIn, hPlEq⟩
          rw [hPlEq] at hu
          rcases Finset.mem_insert.mp hu with rfl | huOld
          · have hLiveC : paperRefinedCellIsLive p.R0 c := (paperRefinedCell_active_properties hmLt hcAct).2.2.1
            have hcNe : c ≠ c₀ := fun h => hi₀NL (h ▸ hLiveC)
            exact Finset.disjoint_left.mp (paperRefinedCellPts_disjoint hn p.R0 M_dir hcNe) (Finset.mem_inter.mp hwIn).2
          · exact ih hmLt.le u huOld
  constructor
  · unfold conResRawCount band3PathCountRes
    refine Finset.sum_eq_zero fun f hfG => if_neg fun hVal => ?_
    have hi₀NP := (r.not_isPinnedSlot_of_mem_placedSlots hi₀Pl)
    have hReg := (Finset.mem_filter.mp hfG).2.2.2.1 i₀ hi₀NP
    exact hNoPl k hk (f i₀) (hVal.1 i₀ hi₀NP (Finset.mem_filter.mp hi₀Pl).2)
      (band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ hReg)
  · have hRho0 : concreteRhoCell n k c₀ = 0 := by
      unfold concreteRhoCell unifiedStepCellDensityGen
      have hSum0 : (∑ j ∈ Finset.range k, unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
            certStageMass (certStageOfStep n j) c₀) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        unfold unifiedStageCellVelGen
        split_ifs with h1 h2
        · exfalso; apply hi₀NL; unfold paperRefinedCellIsLive; rw [h2]; trivial
        · rfl
        · dsimp only
          split_ifs with h3
          · exfalso; apply hi₀NL; unfold paperRefinedCellIsLive
            cases hPh : c₀.phase1Slice with
            | some _ => trivial
            | none =>
              have hS : (certStageOfStep n j).1 < 10594 := (certStageOfStep n j).2
              exact ⟨h3.1, by omega, by omega⟩
          · rfl
      rw [hSum0, mul_zero]
    unfold conResVRef
    have hProd0 : (∏ i ∈ r.template.placedSlots, concreteRhoCell n k (band3RegionResCell (r.template.region i)) / (n : ℝ)) = 0 :=
      Finset.prod_eq_zero hi₀Pl (by change concreteRhoCell n k c₀ / (n : ℝ) = 0; rw [hRho0, zero_div])
    rw [hProd0, mul_zero, zero_mul]

/-- One-step conditional retirement probability bound for an unretired `r` with `(conResGeo r).Nonempty`
    when all free open slots still satisfy `j + 1 ≤ exitTick`: `P(ret(j + 1) | ℱ_j) ≤ 2 * (p_col_max + 1 / Q_min)`! -/
theorem conRes_oneStep_retire_prob_le
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {Q_min p_col_max : ℝ} (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hNonempty : ∀ c ∈ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      (st.openSet ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hQGe : ∀ c ∈ (concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      Q_min ≤ ((st.openSet ∩ paperRefinedCellPts hn certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ st.openSet → v ∈ st.openSet →
      u ≠ v → RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull hn certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (st.openSet ∩ primLinePts u v) ≤ p_col_max)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNEGeo : (conResGeo hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty)
    (hNotRet : ¬ conResRetired r j st)
    (hExNext : ∀ i ∈ r.freeOpenSlots, j + 1 ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i))) :
    let p := certScheduleBaseActual
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
      if conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then oneStepWeight spec j st s else 0) ≤
      2 * (p_col_max + 1 / Q_min) := by
  intro p spec
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRet
  have hOpenLive := hRetEx.1; have hBdyLive := hRetEx.2
  have hValBdy := conResGeo_nonempty_validBdy hn hm r hNEGeo
  -- Single-point hit probability `≤ 1 / Q_min`:
  have hPtHit : ∀ w : Fin n × Fin n,
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) ({w} : Finset _) ≤ 1 / Q_min := fun w => by
    unfold realHitProb
    calc ∑ c ∈ spec.A_cur j, (if (st.openSet ∩ spec.cellPts c).card = 0 then 0 else
            spec.pCell j c * (((({w} : Finset _) ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((st.openSet ∩ spec.cellPts c).card : ℝ)))
        ≤ ∑ c ∈ spec.A_cur j, spec.pCell j c / Q_min := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hNEc : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
          have hQGc : Q_min ≤ ((st.openSet ∩ spec.cellPts c).card : ℝ) := hQGe c hc
          rw [if_neg hNEc]
          have hC1 : ((({w} : Finset _) ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) ≤ 1 := by
            have := Finset.card_le_card (Finset.inter_subset_left : ({w} : Finset _) ∩ (st.openSet ∩ spec.cellPts c) ⊆ {w})
            rw [Finset.card_singleton] at this; exact_mod_cast this
          have hPc0 := spec.hp0 j c hc
          calc spec.pCell j c * (((({w} : Finset _) ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ) / ((st.openSet ∩ spec.cellPts c).card : ℝ))
              = (spec.pCell j c * ((({w} : Finset _) ∩ (st.openSet ∩ spec.cellPts c)).card : ℝ)) / ((st.openSet ∩ spec.cellPts c).card : ℝ) := by ring
            _ ≤ (spec.pCell j c * 1) / Q_min := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hC1 hPc0) hQPos hQGc
            _ = spec.pCell j c / Q_min := by rw [mul_one]
      _ = (∑ c ∈ spec.A_cur j, spec.pCell j c) / Q_min := by rw [Finset.sum_div]
      _ ≤ 1 / Q_min := div_le_div_of_nonneg_right (spec.hpSum j).le hQPos.le
  -- Valid boundary line hit probability `≤ p_col_max + 1 / Q_min`:
  have hLineHit : ∀ L₀ : Band3BdyLineIdx n, IsValidBdyLine RB2 R_bdy L₀ →
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) (bdyLinePts L₀) ≤ p_col_max + 1 / Q_min := fun L₀ hVal => by
    have hEqOp : realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) (bdyLinePts L₀) =
        realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) (st.openSet ∩ bdyLinePts L₀) := by
      unfold realHitProb; refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs; · rfl
      · have hInt : bdyLinePts L₀ ∩ (st.openSet ∩ spec.cellPts c) =
            (st.openSet ∩ bdyLinePts L₀) ∩ (st.openSet ∩ spec.cellPts c) := by
          ext x; simp only [Finset.mem_inter]; tauto
        rw [hInt]
    rw [hEqOp]
    by_cases h2 : 2 ≤ (st.openSet ∩ bdyLinePts L₀).card
    · rcases Finset.one_lt_card.mp (by omega : 1 < (st.openSet ∩ bdyLinePts L₀).card) with ⟨u, hu, v, hv, huv⟩
      have huO := (Finset.mem_inter.mp hu).1; have huL := (Finset.mem_inter.mp hu).2
      have hvO := (Finset.mem_inter.mp hv).1; have hvL := (Finset.mem_inter.mp hv).2
      have hLineEq : primLinePts u v = bdyLinePts L₀ := by
        unfold bdyLinePts at huL hvL ⊢
        ext x; simp only [primLinePts, Finset.mem_filter, Finset.mem_univ, true_and]
        have huC := (Finset.mem_filter.mp huL).2; have hvC := (Finset.mem_filter.mp hvL).2
        constructor
        · intro hx
          have h1 : Collinear (Process.toZ L₀.1) (Process.toZ u) (Process.toZ v) :=
            collinear_trans_of_ne (fun h => hVal.1 (toZ_injective h)) huC hvC
          by_cases hxu : x = u
          · rw [hxu]; exact huC
          · have h2' : Collinear (Process.toZ L₀.1) (Process.toZ u) (Process.toZ x) :=
              (collinear_symm_123 (collinear_trans_of_ne (fun h => huv (toZ_injective h))
                (collinear_symm_123 h1).2.2.2.1 hx)).1
            by_cases huL1 : u = L₀.1
            · rw [huL1] at hx
              exact collinear_trans_of_ne (fun h => huv (huL1.trans (toZ_injective h)))
                (collinear_symm_123 hvC).2.1 hx
            · exact collinear_trans_of_ne (fun h => huL1 (toZ_injective h).symm)
                (collinear_symm_123 huC).2.1 h2'
        · intro hx
          have h1 : Collinear (Process.toZ L₀.1) (Process.toZ u) (Process.toZ v) :=
            collinear_trans_of_ne (fun h => hVal.1 (toZ_injective h)) huC hvC
          have h2' : Collinear (Process.toZ L₀.1) (Process.toZ u) (Process.toZ x) :=
            collinear_trans_of_ne (fun h => hVal.1 (toZ_injective h)) huC hx
          by_cases huL1 : u = L₀.1
          · rw [huL1]; exact collinear_trans_of_ne (fun h => hVal.1 (toZ_injective h)) hvC hx
          · exact collinear_trans_of_ne (fun h => huL1 (toZ_injective h)) (collinear_symm_123 h1).1 (collinear_symm_123 h2').1
      have hHtEq : rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) = bdyLineHeight L₀ := by
        unfold bdyLineHeight Process.toZ; dsimp only
        have huC := (Finset.mem_filter.mp huL).2; have hvC := (Finset.mem_filter.mp hvL).2
        by_cases huL1 : u = L₀.1
        · subst huL1
          exact primVec_collinear_rInfVec_eq huv.symm hVal.1.symm (collinear_symm_123 hvC).2.1
        · have h1 := primVec_collinear_rInfVec_eq huL1 hVal.1.symm (collinear_symm_123 huC).2.1
          have hColUV : Collinear (Process.toZ u) (Process.toZ L₀.1) (Process.toZ v) :=
            (collinear_symm_123 (collinear_trans_of_ne (fun h => hVal.1 (toZ_injective h)) huC hvC)).1
          have h2' := primVec_collinear_rInfVec_eq huv.symm (Ne.symm huL1) (collinear_symm_123 hColUV).2.1
          rw [h2', ← h1]
          simpa [bdyLineHeight, Process.toZ] using bdyLineHeight_symm u L₀.1
      rw [← hLineEq]
      have hC := hColHit u v huO hvO huv (hHtEq.symm ▸ hVal.2.1)
      linarith [show 0 ≤ 1 / Q_min by positivity]
    · push Not at h2
      by_cases h0 : (st.openSet ∩ bdyLinePts L₀).card = 0
      · have hEmp : st.openSet ∩ bdyLinePts L₀ = ∅ := Finset.card_eq_zero.mp h0
        rw [hEmp]; unfold realHitProb; simp; positivity
      · have h1 : (st.openSet ∩ bdyLinePts L₀).card = 1 := by omega
        rcases Finset.card_eq_one.mp h1 with ⟨w, hw⟩
        rw [hw]; linarith [hPtHit w]
  -- Case split on tier of `r`!
  cases r with
  | tier0 v z T =>
    have hSub : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        conResRetired (ConResIdx.tier0 v z T) (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) →
        s.1 ∈ ({v} : Finset _) ∨ s.1 ∈ ({z} : Finset _) := fun s hRet => by
      unfold conResRetired at hRet
      rcases hRet with ⟨i, hi, hNL | hEx⟩ | (hv | hz)
      · exact absurd (hOpenLive i hi).1 hNL
      · exact absurd hEx (not_lt_of_ge (hExNext i hi))
      · unfold stepFromCoins at hv; rcases Finset.mem_insert.mp hv with hEq | hIn
        · exact Or.inl (Finset.mem_singleton.mpr hEq.symm)
        · exact absurd hIn hBdyLive.1
      · unfold stepFromCoins at hz; rcases Finset.mem_insert.mp hz with hEq | hIn
        · exact Or.inr (Finset.mem_singleton.mpr hEq.symm)
        · exact absurd hIn hBdyLive.2
    have hO := oneStepWeight_prob_le_realHit_add spec j st hSub
    linarith [hPtHit v, hPtHit z]
  | tier1 L₁ z T =>
    have hSub : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        conResRetired (ConResIdx.tier1 L₁ z T) (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) →
        s.1 ∈ bdyLinePts L₁ ∨ s.1 ∈ ({z} : Finset _) := fun s hRet => by
      unfold conResRetired at hRet
      rcases hRet with ⟨i, hi, hNL | hEx⟩ | (hL1 | hz)
      · exact absurd (hOpenLive i hi).1 hNL
      · exact absurd hEx (not_lt_of_ge (hExNext i hi))
      · unfold stepFromCoins at hL1; dsimp only at hL1
        by_contra hNot; push Not at hNot
        have hEq : insert s.1 st.placed ∩ bdyLinePts L₁ = st.placed ∩ bdyLinePts L₁ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => hNot.1 (h ▸ h2)), h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        rw [hEq] at hL1; omega
      · unfold stepFromCoins at hz; rcases Finset.mem_insert.mp hz with hEq | hIn
        · exact Or.inr (Finset.mem_singleton.mpr hEq.symm)
        · exact absurd hIn hBdyLive.2
    have hO := oneStepWeight_prob_le_realHit_add spec j st hSub
    linarith [hLineHit L₁ hValBdy, hPtHit z]
  | tier2 L₁ L₂ T =>
    have hSub : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        conResRetired (ConResIdx.tier2 L₁ L₂ T) (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) →
        s.1 ∈ bdyLinePts L₁ ∨ s.1 ∈ bdyLinePts L₂ := fun s hRet => by
      unfold conResRetired at hRet
      rcases hRet with ⟨i, hi, hNL | hEx⟩ | (hL1 | hL2)
      · exact absurd (hOpenLive i hi).1 hNL
      · exact absurd hEx (not_lt_of_ge (hExNext i hi))
      · unfold stepFromCoins at hL1; dsimp only at hL1
        by_contra hNot; push Not at hNot
        have hEq : insert s.1 st.placed ∩ bdyLinePts L₁ = st.placed ∩ bdyLinePts L₁ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => hNot.1 (h ▸ h2)), h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        rw [hEq] at hL1; omega
      · unfold stepFromCoins at hL2; dsimp only at hL2
        by_contra hNot; push Not at hNot
        have hEq : insert s.1 st.placed ∩ bdyLinePts L₂ = st.placed ∩ bdyLinePts L₂ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => hNot.2 (h ▸ h2)), h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        rw [hEq] at hL2; omega
    have hO := oneStepWeight_prob_le_realHit_add spec j st hSub
    linarith [hLineHit L₁ hValBdy.1, hLineHit L₂ hValBdy.2]

/-- Uniform deterministic bound on `conResRawCount r (stepFromCoins ...)` across EVERY `OneStepOutcome s`
    with `s.1 ∈ st.openSet`, using `F_pl` + `card_conBase_pin_le`! -/
theorem conResRawCount_next_le
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ}
    (hn8 : 8 ≤ n) (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hInv : StateInvariant j st.toProcessState)
    (hDisj : Disjoint st.openSet st.placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j st)
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j st)
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j st)
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con j st)
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNotRet : ¬ conResRetired r j st)
    (w : Fin n × Fin n) (virt : PaperBand1LineIdx n certScheduleBaseActual.R0 → Bool)
    (thin : (Fin n × Fin n) → Bool) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_pin : ℝ := max
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2)
      (40000 * (max 64 C_stk1) ^ M)
    0 ≤ conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (stepFromCoins spec.linePts st w virt thin) ∧
    conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (stepFromCoins spec.linePts st w virt thin) ≤
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con + (M : ℝ) * C_pin * (1 / (RB2 : ℝ))) *
        conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
  intro p hn spec D C_pin
  set next := stepFromCoins spec.linePts st w virt thin
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRet
  have hOpenLive := hRetEx.1; have hBdyLive := hRetEx.2
  constructor
  · unfold conResRawCount band3PathCountRes; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · let F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
    let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun t => r.template.midPlaced t = true
    let F_cre (j_mid : Fin r.pathLen) := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ conFreeSlots r {j_mid}, IsSlotActiveAt st P_old i (f i)) ∧ f (midSlot j_mid) = w
    have hSub : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f => IsBand3StateValidRes r.template r.isPinnedSlot next f) ⊆
        F_pl ∪ P_old.biUnion F_cre := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hVal⟩
      have hInj := (Finset.mem_filter.mp hfG).2.1
      have hAllOp : ∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet := fun i hi =>
        stepFromCoins_openSet_subset spec.linePts st w virt thin
          (hVal.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
      by_cases hAllPl : ∀ i ∈ r.template.placedSlots, f i ∈ st.placed
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, hAllPl, hAllOp⟩)
      · push Not at hAllPl; rcases hAllPl with ⟨i₀, hi₀Pl, hi₀Not⟩
        have hN := hVal.1 i₀ (r.not_isPinnedSlot_of_mem_placedSlots hi₀Pl) (Finset.mem_filter.mp hi₀Pl).2
        unfold next stepFromCoins at hN
        have hfi₀W : f i₀ = w := (Finset.mem_insert.mp hN).resolve_right hi₀Not
        have hi₀Odd : i₀.1 % 2 = 1 := by
          have hP := (Finset.mem_filter.mp hi₀Pl).2; unfold Band3PathTemplateRes.isPlaced at hP
          split_ifs at hP with hO; exact hO
        let j_mid : Fin r.pathLen := ⟨i₀.1 / 2, by have := i₀.2; omega⟩
        have hi₀Mid : i₀ = midSlot j_mid := Fin.ext (by dsimp [midSlot, j_mid]; omega)
        have hjM : j_mid ∈ P_old := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hP := (Finset.mem_filter.mp hi₀Pl).2; rwa [hi₀Mid, Band3PathTemplateRes.isPlaced_midSlot] at hP⟩
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j_mid, hjM, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hi₀Mid ▸ hfi₀W⟩⟩)
        unfold IsSlotActiveAt
        by_cases hPl : ∃ t ∈ P_old, i = midSlot t
        · rw [if_pos hPl]; rcases hPl with ⟨t, ht, rfl⟩
          have htNe : midSlot t ≠ i₀ := fun h => (Finset.mem_filter.mp hi).2.2 j_mid (Finset.mem_singleton_self _) (h.trans hi₀Mid)
          have htPl : midSlot t ∈ r.template.placedSlots := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp ht).2⟩
          have hNt := hVal.1 (midSlot t) (r.not_isPinnedSlot_of_mem_placedSlots htPl) (Finset.mem_filter.mp htPl).2
          unfold next stepFromCoins at hNt
          exact (Finset.mem_insert.mp hNt).resolve_left fun hEq => htNe (hInj (hEq.trans hfi₀W.symm))
        · rw [if_neg hPl]
          refine hAllOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
          unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
          · by_contra hT; push Not at hT
            exact hPl ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rfl
    -- Bound `F_pl.card`:
    have hFplCard : (F_pl.card : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * conResVScale hn M_dir RB2 R_bdy hm D₀ r j :=
      conRes_Fpl_card_le (by omega) hm hCcon st hConSame r hOpenLive (by cases r <;> exact hBdyLive)
    -- Bound each `(F_cre j_mid).card ≤ C_pin * (1 / RB2) * conResVScale r j` via `card_conBase_pin_le`!
    have hFcreCard : ∀ j_mid ∈ P_old, ((F_cre j_mid).card : ℝ) ≤ C_pin * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := fun j_mid hjM => by
      have hPin := card_conBase_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
        hCstk1 hCcon hInv hDisj hHS hStk1 hPreExt hConSame hQSlLo hMomMicro hMomBdy hMLo hMHi r (by cases r <;> exact hBdyLive)
        P_old ({j_mid} : Finset _) (Finset.singleton_nonempty j_mid)
        (fun i hi hNP => by
          refine hOpenLive i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
          unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
          · by_contra hT; push Not at hT
            exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rfl) (fun _ => w)
      simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at hPin
      have hMidFree : midSlot j_mid ∈ conFreeSlots r ∅ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun _ h => (Finset.notMem_empty _ h).elim⟩
        have hPl : midSlot j_mid ∈ r.template.placedSlots := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩
        exact (r.not_isPinnedSlot_of_mem_placedSlots hPl)
      have hSetEq : conFreeSlots r ∅ = insert (midSlot j_mid) (conFreeSlots r {j_mid}) := by
        ext i; simp only [conFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          false_implies, implies_true, and_true, Finset.mem_insert, Finset.mem_singleton, forall_eq]
        by_cases hEq : i = midSlot j_mid
        · subst hEq; simp [hMidFree, (Finset.mem_filter.mp hMidFree).2.1]
        · simp [hEq]
      have hNotIn : midSlot j_mid ∉ conFreeSlots r {j_mid} := fun h => (Finset.mem_filter.mp h).2.2 j_mid (Finset.mem_singleton_self _) rfl
      have hWtMid : slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region (midSlot j_mid) = 1 / (n : ℝ) := by
        unfold slotWtAt; rw [if_pos ⟨j_mid, hjM, rfl⟩]
      have hProdEq : (conResGeoFloor r / (n : ℝ)) * ∏ i ∈ conFreeSlots r {j_mid}, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i =
          conResGeoFloor r * ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i := by
        rw [hSetEq, Finset.prod_insert hNotIn, hWtMid]; ring
      have hSc := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm r
      have hCpin0 : 0 ≤ C_pin := le_trans (by positivity : (0 : ℝ) ≤ 40000 * (max 64 C_stk1) ^ M) (le_max_right _ _)
      have hEq1 : (F_cre j_mid).card = ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r {j_mid}, IsSlotActiveAt st P_old i (f i)) ∧ f (midSlot j_mid) = w).card := rfl
      rw [hEq1]
      calc _ ≤ C_pin * (1 / (RB2 : ℝ)) * ((conResGeoFloor r / (n : ℝ)) *
              ∏ i ∈ conFreeSlots r {j_mid}, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) := by linarith [hPin]
        _ = C_pin * (1 / (RB2 : ℝ)) * (conResGeoFloor r *
              ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) := by rw [hProdEq]
        _ ≤ C_pin * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := mul_le_mul_of_nonneg_left hSc (by positivity)
    have hPoldLe : (P_old.card : ℝ) ≤ (M : ℝ) := by
      have h1 : P_old.card ≤ r.pathLen := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
      have h2 : r.pathLen ≤ M := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
      exact_mod_cast le_trans h1 h2
    have hCpin0 : 0 ≤ C_pin := le_trans (by positivity : (0 : ℝ) ≤ 40000 * (max 64 C_stk1) ^ M) (le_max_right _ _)
    have hCountEq : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r next =
        (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f => IsBand3StateValidRes r.template r.isPinnedSlot next f)).card : ℝ) := by
      unfold conResRawCount band3PathCountRes conResGeo; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hCountEq]
    have hU : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f => IsBand3StateValidRes r.template r.isPinnedSlot next f)).card : ℝ) ≤
        (F_pl.card : ℝ) + ∑ j_mid ∈ P_old, ((F_cre j_mid).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hSub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hSumCre : ∑ j_mid ∈ P_old, ((F_cre j_mid).card : ℝ) ≤
        (M : ℝ) * C_pin * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
      calc _ ≤ ∑ _j ∈ P_old, (C_pin * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) := Finset.sum_le_sum hFcreCard
        _ = (P_old.card : ℝ) * (C_pin * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (C_pin * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) :=
            mul_le_mul_of_nonneg_right hPoldLe (mul_nonneg (by positivity) (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j).le)
        _ = _ := by ring
    linarith

/-- Helper: `(1 / ρ_i) * conResVScaleExact r j ≤ ((egloL n)^{3 q.Mfac} / egloEClock p n j) * conResWCrit q r j`
    for any placed slot `i ∈ r.template.placedSlots` with `0 < ρ_i`! -/
private lemma inv_rho_mul_vScaleExact_le_wCrit (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ} (hn3 : 3 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hm : 0 < m_micro) (hMLe : M ≤ certScheduleBaseActual.Mstk)
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (i₀ : Fin (2 * r.pathLen + 1)) (hi₀Pl : i₀ ∈ r.template.placedSlots)
    (hρPos : 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i₀))) :
    let hn : 0 < n := by omega
    (1 / concreteRhoCell n j (band3RegionResCell (r.template.region i₀))) *
      conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j ≤
    ((egloL n) ^ (3 * q.Mfac) / egloEClock certScheduleBaseActual n j) *
      conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j := by
  intro hn
  let p := certScheduleBaseActual
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLPos : 0 < egloL n := egloL_pos (by omega)
  have hEPos : 0 < egloEClock p n j := egloEClock_pos p n j
  have hVS0 := (conResVScale_pos hn3 M_dir RB2 R_bdy hm D₀ r j).le
  have hB0B := conBeta0Prod_bounds hn hM hDiv80k hMSize hnSize hMLe hjN r
  have hB00 : 0 ≤ conBeta0Prod r j := le_trans (pow_nonneg conBeta0Lo_pos.le _) hB0B.1
  have hInvB0 : 1 ≤ conBeta0Inv := conBeta0Inv_ge_one
  have hExpGe1 : 1 ≤ Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) :=
    Real.one_le_exp (mul_nonneg (conK2Post_pos q).le (by positivity))
  have hPlLe : (1 / concreteRhoCell n j (band3RegionResCell (r.template.region i₀))) *
      (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) ≤
      ∏ i ∈ r.template.placedSlots,
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1) := by
    rw [← Finset.mul_prod_erase r.template.placedSlots _ hi₀Pl, ← Finset.mul_prod_erase r.template.placedSlots _ hi₀Pl]
    have hCancel : (1 / concreteRhoCell n j (band3RegionResCell (r.template.region i₀))) *
        (concreteRhoCell n j (band3RegionResCell (r.template.region i₀)) *
          ∏ i ∈ r.template.placedSlots.erase i₀, concreteRhoCell n j (band3RegionResCell (r.template.region i))) =
        1 * ∏ i ∈ r.template.placedSlots.erase i₀, concreteRhoCell n j (band3RegionResCell (r.template.region i)) := by
      field_simp [hρPos.ne']
    rw [hCancel]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun i _ => concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i))) fun i _ => ?_)
      (Finset.prod_nonneg fun i _ => concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i))) ?_
    · have h1 := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i₀)))).1
      nlinarith
    · have h1 := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i)))).1
      have h2 := concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i))
      nlinarith
    · have h1 := (localAmp_bounds (conK1Post_pos q).le hLogPos (concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i₀)))).1
      nlinarith
  have hOpLe : (∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ≤
      ∏ i ∈ r.freeOpenSlots,
        ∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1) := by
    have hB1NN : ∀ (c : PaperRefinedCell p.R0) (d : PaperBand1DirIdx p.R0), 0 ≤ concreteBeta1Cell M_dir n j c d := fun c d => by
      unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => hB1NN _ _) fun i _ =>
      Finset.prod_le_prod₀ (fun _ _ => hB1NN _ _) fun d _ => ?_
    have h2 := hB1NN (band3RegionResCell (r.template.region i)) d
    have h1 := (localAmp_bounds (conK1Post_pos q).le hLogPos h2).1
    nlinarith
  have hCancelLE : ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) *
      (egloEClock p n j * (egloL n) ^ (-(3 * (q.Mfac : ℝ)))) = 1 := by
    have hLP : (egloL n) ^ (3 * q.Mfac) * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) = 1 := by
      rw [show (egloL n) ^ (3 * q.Mfac) = (egloL n) ^ ((3 * (q.Mfac : ℝ))) by
            rw [show (3 * (q.Mfac : ℝ)) = ((3 * q.Mfac : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast],
          ← Real.rpow_add hLPos, add_neg_cancel, Real.rpow_zero]
    field_simp [hEPos.ne']; linarith
  unfold conResVScaleExact conResVScaleFull conResWCrit conResPostGVVScaleExact
  have hProd := mul_le_mul hPlLe hOpLe (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le)
    (Finset.prod_nonneg fun i _ => mul_nonneg (localAmp_pos _ _ _).le (by linarith [concreteRhoCell_nonneg (n := n) j (band3RegionResCell (r.template.region i))]))
  have h1Le : 1 ≤ conBeta0Inv * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) := by nlinarith
  have h2 := mul_le_mul h1Le hProd (mul_nonneg (mul_nonneg (div_nonneg zero_le_one hρPos.le) (Finset.prod_nonneg fun _ _ => concreteRhoCell_nonneg j _)) (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by
    unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le)) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hVS0 hB00)
  have hLHS : (1 / concreteRhoCell n j (band3RegionResCell (r.template.region i₀))) *
      (conResVScale hn M_dir RB2 R_bdy hm D₀ r j *
        (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) * conBeta0Prod r j) =
      1 * (((1 / concreteRhoCell n j (band3RegionResCell (r.template.region i₀))) *
        (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)))) *
        (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)) *
      (conResVScale hn M_dir RB2 R_bdy hm D₀ r j * conBeta0Prod r j) := by ring
  have hRHS : ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) *
      (conBeta0Inv * (egloEClock p n j * egloL n ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) *
        (∏ i ∈ r.template.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1)) *
        (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1)) *
        conResVScale hn M_dir RB2 R_bdy hm D₀ r j * conBeta0Prod r j)) =
      (((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * (egloEClock p n j * egloL n ^ (-(3 * (q.Mfac : ℝ))))) *
      (conBeta0Inv * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ))) *
        ((∏ i ∈ r.template.placedSlots, localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
          (concreteRhoCell n j (band3RegionResCell (r.template.region i)) + 1)) *
        (∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) *
            (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d + 1))) *
      (conResVScale hn M_dir RB2 R_bdy hm D₀ r j * conBeta0Prod r j)) := by ring
  rw [hLHS, hRHS, hCancelLE, one_mul]; linarith [h3]


lemma not_rule_of_lt_prefixStop {S : Type*} {N j : ℕ}
    (rule : FailureRule S N) (ω : Fin (N + 1) → S) (hjLt : j < prefixStop rule ω)
    (m : Fin (N + 1)) (hmLe : m.1 ≤ j) : ¬ rule m (pathPrefix ω m) := fun hBad =>
  Nat.not_le_of_lt hjLt (le_trans ((firstFailure_le_iff (fun k => rule k (pathPrefix ω k)) m).mpr ⟨m, le_rfl, hBad⟩) hmLe)

lemma lt_prefixStop_of_all_not_rule {S : Type*} {N : ℕ}
    (rule : FailureRule S N) (ω : Fin (N + 1) → S) (k : ℕ) (hkN : k ≤ N)
    (hAll : ∀ m : Fin (N + 1), m.1 ≤ k → ¬ rule m (pathPrefix ω m)) :
    k < prefixStop rule ω := by
  by_contra hLe; push Not at hLe
  rcases (firstFailure_le_iff (fun m => rule m (pathPrefix ω m)) ⟨k, Nat.lt_succ_of_le hkN⟩).mp hLe with ⟨m, hmLe, hBad⟩
  exact hAll m hmLe hBad

set_option maxHeartbeats 4800000 in
/-- **MASTER POST-ACTIVATION SUPERMARTINGALE DRIFT THEOREM (`condExp_conResPostZProc_le_zero`)**:
    Unified for BOTH `E_con^+` (`M ∈ [p.Maux, p.Mstk - 1]`, `sgn = true`) AND `E_con` (`M = p.Mstk`,
    `sgn ∈ {true, false}`)! On ANY critical-window step `k_act < j < N` with `-W_crit(r, j) < Z(j, ω) < 0`
    and good-state + child-tracking hypotheses, proves `E[Z(j + 1) - Z(j) | ℱ_j](ω) ≤ 0`! -/
theorem condExp_conResPostZProc_le_zero (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ}
    (hn8 : 8 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hR0RB2 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (sgn : Bool) (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hSgnM : sgn = false → 3 * certScheduleBaseActual.Maux + 4 ≤ r.pathLen)
    (hPlLive : ∀ i ∈ r.template.placedSlots,
      paperRefinedCellIsLive certScheduleBaseActual.R0 (band3RegionResCell (r.template.region i)))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    (hkActLt : conResKAct (N := Nat.floor (certMass * (n : ℝ))) q r < j)
    {C_stk1 C_con Q_min p_col_max M_4cyc M_cone R1_max H_sl_max P_thin_max δ_B3_max c_Q ε_area C_step : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (hQPos : 0 < Q_min) (hColNN : 0 ≤ p_col_max) (hM4NN : 0 ≤ M_4cyc) (hMconeNN : 0 ≤ M_cone)
    (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max) (hδB3NN : 0 ≤ δ_B3_max)
    (hcQ0 : 0 ≤ c_Q) (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2) (hCstep0 : 0 ≤ C_step)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hQGe : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      Q_min ≤ (((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hColHit : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (st.openSet ∩ primLinePts u v) ≤ p_col_max)
    (hM4 : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → ((allFourCycleMidpoints certScheduleBaseActual.R0 (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed
        (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet u v).card : ℝ) ≤ M_4cyc)
    (hCone : ∀ u v : Fin n × Fin n, u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet → v ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet →
      u ≠ v → RB2 < rInfVec (primVec ((v.1.1 : ℤ) - (u.1.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ))) →
      ∀ d : PaperBand1DirIdx certScheduleBaseActual.R0,
        let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
        let l := band1LineOfPtDir d u
        (((st.openSet ∩ latticeLinePts l.dir l.toLatticeIntercept) ∩ geometricBlocked st.placed v).card : ℝ) ≤ 1 + M_cone)
    (hSlackAll : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l ∧
      spec.targetRate j l ≤ 1 ∧
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) < 1)
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hSlAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      band2DelProb spec j st u ≤ spec.hLowMax j ∧
      (spec.hLowMax j - band2DelProb spec j st u) + spec.pSub j u ≤ 1 ∧
      band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧
      pThinOfState spec j st u ≤ P_thin_max)
    (hB3Pt : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      |band3DelProb spec j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u -
        concreteAlphaDiscDerivGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
          certStageMass (certStageOfStep n) (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2 j u *
          (Real.log (n : ℝ) / (n : ℝ))| ≤ δ_B3_max)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2
      certScheduleBaseActual.C0 certScheduleBaseActual.eta1
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotQ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir RB2 c_Q
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir, 0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm' : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm' ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hAreaAll : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hConAll : ∀ M' : ℕ, certScheduleBaseActual.Maux ≤ M' → M' ≤ certScheduleBaseActual.Mstk →
      ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M' hm C_con j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hTrack : ConTrackAt q (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm (!sgn) j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    -- Exact step bounds from `conResBarrierExact_and_vRef_step_bounds`:
    (hStepBounds :
      let p := certScheduleBaseActual
      let hn : 0 < n := by omega
      let hExit := conResHExit hn M_dir RB2 r j
      let hCre := conResCreateLin r j
      let hPro := conResPromoLin r j
      let vRef0 := conResVRef hn M_dir RB2 R_bdy hm D₀ r j
      let vRef1 := conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1)
      let vSc0 := conResVScale hn M_dir RB2 R_bdy hm D₀ r j
      let vScEx0 := conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j
      let fV0 := conResFV n j
      let W0 := conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j
      (∀ i ∈ r.template.placedSlots, 0 < concreteRhoCell n j (band3RegionResCell (r.template.region i))) ∧
      (∀ i ∈ r.freeOpenSlots, ∀ d : PaperBand1DirIdx p.R0,
        r.template.sig i d = true → 0 < concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) ∧
      |vRef1 - vRef0 - (-hExit + hCre + hPro) * vRef0| ≤
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 ∧
      ∃ θLogDeriv : ℝ, 0 ≤ θLogDeriv ∧
        (20 * (q.Mfac : ℝ) * (conPsiEff + p.uMax + p.Cdir) * Real.log (n : ℝ) ≤ θLogDeriv ∨
         ((r.freeOpenSlots.card : ℝ) + 1) * conPsiEff * (conBeta0Inv * conResPostGV q r j) ≤
           0.25 * ((1 / 100 : ℝ) * p.c0) * fV0) ∧
        (((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) +
          (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q -
                (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ) - 2 * hExit) * W0 -
          C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (vSc0 + W0) ≤
          conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) -
            conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j)
    -- Clean scalar smallness hypotheses (discharged for all `n ≥ N_drift` via `tendsto_pow_log_div_rpow`!):
    (hTolHalf :
      let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
      let c_beta : ℝ := (0.225 * certEpsDir) ^ D
      3 * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * c_beta)
    (hErrPickLe :
      let D := Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)
      let c_beta : ℝ := (0.225 * certEpsDir) ^ D
      2 * ε_area + (6 / c_beta) * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ 1 / 10)
    (hSmallRemF :
      let p := certScheduleBaseActual
      let K_op : ℕ := 2 * p.Mstk + 1
      2 * (K_op : ℝ) * δ_B3_max ≤ 0.60 * ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * conResFV n j)
    (hSmallRemW :
      let p := certScheduleBaseActual
      let D := Fintype.card (PaperBand1DirIdx p.R0)
      let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
      let K_op : ℕ := 2 * p.Mstk + 1
      let Dm_max : ℕ := K_op * D + K_op
      let c_beta : ℝ := (0.225 * certEpsDir) ^ D
      let errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
      let pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
      let C_w : ℝ := max 64 C_stk1
      let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
      let C_same : ℝ := (2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
      let C_selfGB : ℝ := 200000000 * ((K_ref : ℝ) * C_stk1 * C_same + C_same + C_gbT + 1) * C_w ^ p.Mstk
      let C_pin : ℝ := max ((2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
      let C_ex : ℝ := (320000 : ℝ) ^ p.Mstk
      let C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
      let C_G : ℝ := (2 : ℝ) ^ (D * K_op) * C_con + (p.Mstk : ℝ) * C_pin + C_con + 2 * C_ex + 2 * (C_ex + 2 * C_W)
      let L_mult : ℝ := (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)
      2 * (K_op : ℝ) * δ_B3_max +
      ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
       ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
         ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) +
       (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
         ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) +
       2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
       2 * (p_col_max + 1 / Q_min) * C_G) * L_mult +
      C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
      2 * (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) ≤
      conK2Post q / (n : ℝ))
    -- Critical-window hypotheses at `j`:
    (hZLo :
      let hn : 0 < n := by omega
      let Z := fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn;
      (-conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j) < liftPrefixProc Z () j ω)
    (hZHi :
      let hn : 0 < n := by omega
      let Z := fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn
      liftPrefixProc Z () j ω < 0) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let Z := fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn
    μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω ≤ 0 := by
  intro p hn N spec μ ℱ Z
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set k_act := conResKAct (N := N) q r
  set G := fun k s => conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn k s
  have hZId := conResPostZProc_identities q hn M_dir RB2 R_bdy hm D₀ r sgn
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  -- Case 1: If `r` already retired at or before `j` (or some free open slot exits `< j + 1`), then `ΔZ_j ≡ 0` on the fiber!
  by_cases hAlreadyRet : conResRetired r k_act (ω ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩) ∨
      ¬ (j < prefixStop (conResFullRetireRule (N := N) r) ω)
  · have hZero : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω = 0 := by
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
      rw [hZId.2.2 j hj ω' hkActLt.le, if_neg]
      rintro ⟨hNR, hLt⟩
      rcases hAlreadyRet with hR0 | hNotLt
      · apply hNR
        have hEq := agree_of_pathFiltration_eq hj.le hH ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ hkActLt.le
        rwa [hEq]
      · apply hNotLt
        have hEqStop : j < prefixStop (conResFullRetireRule (N := N) r) ω ↔ j < prefixStop (conResFullRetireRule (N := N) r) ω' := by
          have hM := prefixStop_gt_isMeasurable hj.le (conResFullRetireRule (N := N) r) ω ω' hH.symm
          exact decide_eq_decide.mp hM
        exact hEqStop.mpr (Nat.lt_of_succ_lt hLt)
    rw [hZero]
  push Not at hAlreadyRet
  rcases hAlreadyRet with ⟨hNotRetAct, hjLtStop⟩
  have hAllNotRetJ : ∀ m : Fin (j + 1), ¬ conResRetired r m.1 (ω ⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) hj.le)⟩) := by
    intro m
    have hBad := not_rule_of_lt_prefixStop (conResFullRetireRule (N := N) r) ω hjLtStop
      ⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) hj.le)⟩ (Nat.le_of_lt_succ m.2)
    simpa [conResFullRetireRule, pathPrefix] using hBad
  have hNotRetJ : ¬ conResRetired r j st := hAllNotRetJ (Fin.last j)
  have hZEqG : liftPrefixProc Z () j ω = G j st := by
    unfold liftPrefixProc Z; rw [dif_pos hj.le]
    exact hZId.2.1 ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hkActLt.le (fun m => hAllNotRetJ m)
  -- Case 2: If some free open slot exits strictly before `j + 1`, retirement at `j + 1` is deterministic (`ΔZ_j ≡ 0`)!
  by_cases hExNext : ∀ i ∈ r.freeOpenSlots, j + 1 ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i))
  swap
  · push Not at hExNext; rcases hExNext with ⟨i₁, hi₁, hExLt⟩
    have hZero : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω = 0 := by
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
      rw [hZId.2.2 j hj ω' hkActLt.le, if_neg]
      rintro ⟨_, hLt⟩
      have hNR := not_rule_of_lt_prefixStop (conResFullRetireRule (N := N) r) ω' hLt ⟨j + 1, Nat.succ_lt_succ hj⟩ le_rfl
      apply hNR; unfold conResFullRetireRule conResRetired
      exact Or.inl ⟨i₁, hi₁, Or.inr hExLt⟩
    rw [hZero]
  -- Now `j < prefixStop (conResFullRetireRule r) ω` AND all free open slots still satisfy `j + 1 ≤ exitTick`!
  -- Also `-W_crit(r, j) < G j st` forces `(conResGeo r).Nonempty`!
  have hNEGeo : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hV0 : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st = 0 := by
      unfold conResRawCount band3PathCountRes; change ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, _ = 0; rw [hEmp, Finset.sum_empty]
    have hRef0 : conResVRef hn M_dir RB2 R_bdy hm D₀ r j = 0 := by
      unfold conResVRef; rw [hEmp, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    have hGLe : G j st ≤ -2 * conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j := by
      dsimp only [G]; unfold conResPostRawG conResBarrierExact; rw [hV0, hRef0, sub_self]
      have hFV0 : 0 ≤ conResFV n j * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j := by
        have h1 : 0 ≤ conResFV n j := Real.rpow_nonneg (egloEClock_pos p n j).le _
        have h2 := (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j)
        exact mul_nonneg h1 (le_trans h2.1 h2.2)
      split_ifs <;> linarith
    have hWPos : 0 < conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j := by
      have hVS := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j
      have hL := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl hj.le r
      have hM0 : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by
        have := egloL_pos (by omega : 2 ≤ n); positivity
      exact pos_of_mul_pos_right (lt_of_lt_of_le hVS hL) hM0.le
    linarith [hZLo, hZEqG]
  -- Express `E[ΔZ_j | ℱ_j] = E[(if ¬ ret(j+1) then ΔG_j else 0) | ℱ_j] ≤ E[ΔG_j | ℱ_j] + P(ret(j+1)) * max_s |ΔG_j(s)|`!
  have hCondZ_eq : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω =
      ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        oneStepWeight spec j st s *
          (if ¬ conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then
            G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st
          else 0) := by
    have hEqFib : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω =
        μ.condExp ℱ j (fun ω' =>
          if ¬ conResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then
            G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st
          else 0) ω := by
      rw [← sub_eq_zero, ← finProb_condExp_sub μ ℱ j]
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
      rw [hZId.2.2 j hj ω' hkActLt.le]
      have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st :=
        agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
      have hAtAct : ω' ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ = ω ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ :=
        agree_of_pathFiltration_eq hj.le hH ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ hkActLt.le
      have hPreNR : ∀ m : Fin (j + 1), ¬ conResRetired r m.1 (ω' ⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) hj.le)⟩) := fun m => by
        have hEqM := agree_of_pathFiltration_eq hj.le hH ⟨m.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ m.2) hj.le)⟩ (Nat.le_of_lt_succ m.2)
        rw [hEqM]; exact hAllNotRetJ m
      have hIff : (¬ conResRetired r k_act (ω' ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩) ∧
            j + 1 < prefixStop (conResFullRetireRule (N := N) r) ω') ↔
          ¬ conResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
        rw [hAtAct]; constructor
        · rintro ⟨_, hLt⟩
          exact not_rule_of_lt_prefixStop (conResFullRetireRule (N := N) r) ω' hLt ⟨j + 1, Nat.succ_lt_succ hj⟩ le_rfl
        · intro hNR1; refine ⟨hNotRetAct, ?_⟩
          exact lt_prefixStop_of_all_not_rule (conResFullRetireRule (N := N) r) ω' (j + 1) (Nat.succ_le_of_lt hj) fun m hm => by
            by_cases hmJ : m.1 ≤ j
            · exact hPreNR ⟨m.1, Nat.lt_succ_of_le hmJ⟩
            · have hmEq : m = ⟨j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext (le_antisymm hm (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmJ)))
              rw [hmEq]; exact hNR1
      rw [hAtJ]; by_cases hC : ¬ conResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)
      · rw [if_pos (hIff.mpr hC), if_pos hC, sub_self]
      · rw [if_neg (fun h => hC (hIff.mp h)), if_neg hC, sub_self]
    rw [hEqFib]
    exact fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
      (fun s => if ¬ conResRetired r (j + 1) s then G (j + 1) s - G j st else 0) ω hFib hNotAb hNonempty
  -- Bound the retirement shift `≤ 2 * (p_col_max + 1 / Q_min) * C_G * vScale`!
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set K_ref := (paperRefinedCellFinset p.R0 M_dir).card
  set K_op : ℕ := 2 * p.Mstk + 1
  set Dm_max : ℕ := K_op * D + K_op
  set c_beta : ℝ := (0.225 * certEpsDir) ^ D
  set errPick : ℝ := 2 * ε_area + (6 / c_beta) * c_Q * (egloEClock p n j) ^ ((6 : ℝ) / 5)
  set pairCap : ℝ := p_col_max + (2 + M_4cyc + M_cone) / Q_min + 4 * (R1_max + H_sl_max + P_thin_max) ^ 2
  set C_w : ℝ := max 64 C_stk1
  set C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
  set C_same : ℝ := (2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
  set C_selfGB : ℝ := 200000000 * ((K_ref : ℝ) * C_stk1 * C_same + C_same + C_gbT + 1) * C_w ^ p.Mstk
  set C_pin_M : ℝ := max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * C_w ^ M)
  set C_pin : ℝ := max ((2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
  set C_ex : ℝ := (320000 : ℝ) ^ p.Mstk
  set C_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) * ((320001 : ℝ) * Real.exp (conK1Post q)) ^ q.Mfac
  set C_G : ℝ := (2 : ℝ) ^ (D * K_op) * C_con + (p.Mstk : ℝ) * C_pin + C_con + 2 * C_ex + 2 * (C_ex + 2 * C_W)
  set vSc0 := conResVScale hn M_dir RB2 R_bdy hm D₀ r j
  set vScEx0 := conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j
  set fV0 := conResFV n j
  set W0 := conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRetJ
  have hOpenLive := hRetEx.1; have hBdyLive := hRetEx.2
  have hConSame := hConAll M hMLo hMHi
  have hVS0 : 0 < vSc0 := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogNN : 0 ≤ Real.log (n : ℝ) := by linarith [hLogGe1]
  have hUmaxPos : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) (by unfold certEpsDir; norm_num)) D
  have hErrPick0 : 0 ≤ errPick := add_nonneg (mul_nonneg (by norm_num) hε0)
    (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hcBetaPos.le) hcQ0) (Real.rpow_nonneg (egloEClock_pos p n j).le _))
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCgbT0 : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
    (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg K_ref))
  have hCsame0 : 0 ≤ C_same := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
    (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hCself0 : 0 ≤ C_selfGB := mul_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_ref) hCstk1) hCsame0) hCsame0) hCgbT0) zero_le_one)) (pow_nonneg hCw0 _)
  have hCpin0 : 0 ≤ C_pin := le_trans (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)) (le_max_right _ _)
  have hCex0 : 0 ≤ C_ex := pow_nonneg (by norm_num) _
  have hCW0 : 0 ≤ C_W := mul_nonneg (mul_nonneg conBeta0Inv_pos.le (Real.exp_pos _).le)
    (pow_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) _)
  have hCG0_val : 0 ≤ C_G := add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
    (mul_nonneg (Nat.cast_nonneg _) hCpin0)) hCcon) (mul_nonneg (by norm_num) hCex0)) (mul_nonneg (by norm_num) (add_nonneg hCex0 (mul_nonneg (by norm_num) hCW0)))
  have hPairCap0 : 0 ≤ pairCap := add_nonneg (add_nonneg hColNN
    (div_nonneg (add_nonneg (add_nonneg (by norm_num) hM4NN) hMconeNN) hQPos.le)) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hW0NN : 0 ≤ W0 := by
    have hL := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl hj.le r
    have hM0 : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) :=
      mul_pos (pow_pos (egloL_pos (by omega : 2 ≤ n)) _) (Real.rpow_pos_of_pos hnPos _)
    exact (pos_of_mul_pos_right (lt_of_lt_of_le hVS0 hL) hM0.le).le
  have hB0 := conResBarrierExact_le_const_vScale (RB2 := RB2) (R_bdy := R_bdy) q hQD (by omega) hm hMHi r hj.le
  have hB1 := conResBarrierExact_le_const_vScale (RB2 := RB2) (R_bdy := R_bdy) q hQD (by omega) hm hMHi r (Nat.succ_le_of_lt hj)
  have hVS1Le : conResVScale hn M_dir RB2 R_bdy hm D₀ r (j + 1) ≤ vSc0 := conResVScale_anti (RB2 := RB2) (R_bdy := R_bdy) (by omega) hm r (Nat.le_succ j)
  have hAbsDeltaG : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
      |G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st| ≤ C_G * vSc0 := fun s => by
    have hNxt := conResRawCount_next_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
      hMLo hMHi hCstk1 hCcon st hInvSt hDisj hHS hStk1 hPreExt hConSame hQSlLo hMomMicro hMomBdy r hNotRetJ s.1 s.2.1 s.2.2
    have hStV0 : 0 ≤ conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st := by
      unfold conResRawCount band3PathCountRes; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hStVLe : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st ≤ C_con * vSc0 := hConSame r hOpenLive (by cases r <;> exact hBdyLive)
    have hRef0 := conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j
    have hRef1 := conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r (j + 1)
    have hB0NN : 0 ≤ conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j := by
      unfold conResBarrierExact
      have hW0NN : 0 ≤ W0 := by
        have hL := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl hj.le r
        have hM0 : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by have := egloL_pos (by omega : 2 ≤ n); positivity
        exact (pos_of_mul_pos_right (lt_of_lt_of_le hVS0 hL) hM0.le).le
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg (egloEClock_pos p n j).le _) (le_trans hRef0.1 hRef0.2)) (by linarith)
    have hB1NN : 0 ≤ conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) := by
      unfold conResBarrierExact
      have hW1NN : 0 ≤ conResWCrit q hn M_dir RB2 R_bdy hm D₀ r (j + 1) := by
        have hVS1 := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r (j + 1)
        have hL := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl (Nat.succ_le_of_lt hj) r
        have hM0 : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by have := egloL_pos (by omega : 2 ≤ n); positivity
        exact (pos_of_mul_pos_right (lt_of_lt_of_le hVS1 hL) hM0.le).le
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg (egloEClock_pos p n (j + 1)).le _) (le_trans hRef1.1 hRef1.2)) (by linarith)
    have hInvRB2 : 1 / (RB2 : ℝ) ≤ 1 := by rw [div_le_one (Nat.cast_pos.mpr hRB2)]; exact_mod_cast hRB2
    have hCpinLe : C_pin_M ≤ C_pin := max_le_max
      (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))) hCcon)
        (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) hMHi]) (by positivity) (by positivity)) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi) (by norm_num))
    have hCpin0 : 0 ≤ C_pin_M := le_trans (by positivity : (0 : ℝ) ≤ 40000 * C_w ^ M) (le_max_right _ _)
    have hVNextLe : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) ≤
        ((2 : ℝ) ^ (D * K_op) * C_con + (p.Mstk : ℝ) * C_pin) * vSc0 := by
      refine le_trans hNxt.2 (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))) hCcon)
        (le_trans (mul_le_mul_of_nonneg_left hInvRB2 (by positivity)) (by rw [mul_one]; exact mul_le_mul (by exact_mod_cast hMHi) hCpinLe hCpin0 (by positivity)))) hVS0.le)
    have hRef0Le : conResVRef hn M_dir RB2 R_bdy hm D₀ r j ≤ C_ex * vSc0 := le_trans hRef0.2 hB0.1
    have hRef1Le : conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) ≤ C_ex * vSc0 :=
      le_trans (le_trans hRef1.2 hB1.1) (mul_le_mul_of_nonneg_left hVS1Le (by positivity))
    have hB1Le : conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) ≤ (C_ex + 2 * C_W) * vSc0 :=
      le_trans hB1.2.2 (mul_le_mul_of_nonneg_left hVS1Le (by have := conBeta0Inv_pos; positivity))
    have hG1 : |G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)| ≤
        ((2 : ℝ) ^ (D * K_op) * C_con + (p.Mstk : ℝ) * C_pin + C_ex + (C_ex + 2 * C_W)) * vSc0 := by
      dsimp only [G]; unfold conResPostRawG
      have h1 : |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
          conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1)| ≤ ((2 : ℝ) ^ (D * K_op) * C_con + (p.Mstk : ℝ) * C_pin + C_ex) * vSc0 :=
        abs_le.mpr ⟨by linarith [hNxt.1, hRef1Le], by linarith [hVNextLe, hRef1.1]⟩
      have h2 : |conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1)| ≤ (C_ex + 2 * C_W) * vSc0 := by
        rw [abs_of_nonneg hB1NN]; exact hB1Le
      split_ifs
      · linarith [abs_sub (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
            conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1)) (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1))]
      · have := abs_sub (-(conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
            conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1))) (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1))
        rw [abs_neg] at this; linarith
    have hG0 : |G j st| ≤ (C_con + C_ex + (C_ex + 2 * C_W)) * vSc0 := by
      dsimp only [G]; unfold conResPostRawG
      have h1 : |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st - conResVRef hn M_dir RB2 R_bdy hm D₀ r j| ≤ (C_con + C_ex) * vSc0 :=
        abs_le.mpr ⟨by linarith [hStV0, hRef0Le], by linarith [hStVLe, hRef0.1]⟩
      have h2 : |conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j| ≤ (C_ex + 2 * C_W) * vSc0 := by
        rw [abs_of_nonneg hB0NN]; exact hB0.2.2
      split_ifs
      · linarith [abs_sub (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st - conResVRef hn M_dir RB2 R_bdy hm D₀ r j)
            (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j)]
      · have := abs_sub (-(conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st - conResVRef hn M_dir RB2 R_bdy hm D₀ r j))
            (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j)
        rw [abs_neg] at this; linarith
    have hTri := abs_sub (G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)) (G j st)
    dsimp only [C_G]; linarith
  have hRetShift : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω ≤
      μ.condExp ℱ j (fun ω' => G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st) ω +
      2 * (p_col_max + 1 / Q_min) * (C_G * vSc0) := by
    rw [hCondZ_eq, fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj (fun s => G (j + 1) s - G j st) ω hFib hNotAb hNonempty]
    have hDiff : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
            (if ¬ conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then
              G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st else 0)) -
          (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
            (G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st)) ≤
        (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          if conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then oneStepWeight spec j st s else 0) *
        (C_G * vSc0) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ => ?_
      have hW0 := oneStepWeight_nonneg spec j st s
      by_cases hRet : conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
      · rw [if_neg (not_not.mpr hRet), if_pos hRet, mul_zero, zero_sub]
        have hLb := (abs_le.mp (hAbsDeltaG s)).1
        have hM := mul_le_mul_of_nonneg_left (show -(G (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) - G j st) ≤ C_G * vSc0 by linarith [hLb]) hW0
        simpa only [mul_neg, neg_mul] using hM
      · rw [if_pos hRet, if_neg hRet, sub_self, zero_mul]
    have hRetP := conRes_oneStep_retire_prob_le hn hm hj hQPos hColNN st hNonempty hQGe hColHit r hNEGeo hNotRetJ hExNext
    have hCG0 : 0 ≤ C_G * vSc0 := mul_nonneg hCG0_val hVS0.le
    linarith [mul_le_mul_of_nonneg_right hRetP hCG0]
  -- Now bound `E[G(j + 1) - G(j) | ℱ_j]` by combining Section 4c + Section 4d + `hStepBounds` + `conRes_two_regime_drift_nonpos`!
  set m := r.freeOpenSlots.card
  set Dm := m * D + m
  set hExit := conResHExit hn M_dir RB2 r j
  set hCre := conResCreateLin r j
  set hPro := conResPromoLin r j
  set vRef0 := conResVRef hn M_dir RB2 R_bdy hm D₀ r j
  set vRef1 := conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1)
  let F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
  let indF : (Fin (2 * r.pathLen + 1) → Fin n × Fin n) → FullProcessState n (PaperBand1LineIdx n p.R0) → ℝ :=
    fun f s => if IsBand3StateValidRes r.template r.isPinnedSlot s f then 1 else 0
  let placedMids : Finset (Fin r.pathLen) := Finset.univ.filter fun j_mid => r.template.midPlaced j_mid = true
  let pickC : PaperRefinedCell p.R0 → ℝ := fun c =>
    if c ∈ spec.A_cur j then spec.pCell j c / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c).card : ℝ) else 0
  let promoSum : ℝ := ∑ i ∈ r.freeOpenSlots,
    ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
      band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
        conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) st
  let createSum : ℝ := ∑ j_mid ∈ placedMids,
    let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
    pickC c₀ * (∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st)
  -- Split `E[V_r(next) - V_r(st) | ℱ_j] = E[∑ F_pl Δind | ℱ_j] + E[∑ (geo \ F_pl) Δind | ℱ_j]`!
  have hVSplit : μ.condExp ℱ j (fun ω' => conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
        conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st) ω =
      μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl, (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω +
      μ.condExp ℱ j (fun ω' => ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
        (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω := by
    rw [← μ.condExp_add ℱ j]; congr 1; funext ω'
    unfold conResRawCount band3PathCountRes
    change (∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩)) -
        (∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, indF f st) = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  -- Pull Section 4c stay+promo drift!
  have hStay := conRes_oneStep_stay_and_promo_drift hn8 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
    hMLo hMHi hj hCstk1 hCcon hQPos hColNN hM4NN hMconeNN hR1NN hHslNN hPthinNN hδB3NN
    ω hProb hNotAb hDisj hNonempty hQGe hColHit hM4 hCone hSlackAll hR1Le hSlAll hB3Pt
    hHS hStk1 hPreExt hConSame hQSlLo hMomMicro hMomBdy r hNotRetJ
  -- Extract step bounds from `hStepBounds`!
  rcases hStepBounds with ⟨hRhoPos, hBetaPos, hRefEuler, θLogDeriv, hθ0, hRegime, hBarStep⟩
  have hHExitB := conResHExit_bounds (RB2 := RB2) (by omega) hM hDiv80k hMSize hnSize hj.le r
  -- Bound `β_tot(c) ≥ c_beta` for every cell `c`!
  have hBetaTotGe : ∀ c : PaperRefinedCell p.R0, c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c.band1Band d) := fun c => by
    dsimp only [c_beta]
    rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
    refine Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ => ?_
    have hΛ0 : 0 ≤ band1CumLoadStep M_dir n j d.1 (c.band1Band d) := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
    have hCap : band1CumLoadStep M_dir n j d.1 (c.band1Band d) ≤ 2 - 0.45 * certEpsDir := by
      have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
        (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d (c.band1Band d)
      have hMono : band1CumLoadStep M_dir n j d.1 (c.band1Band d) ≤ band1CumLoadStep M_dir n N d.1 (c.band1Band d) := by
        unfold band1CumLoadStep band1CumLoadStepGen
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le)
          fun s _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
      have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
      rw [h45] at hEnd; exact le_trans hMono hEnd
    exact betaTotOf_band1ParamOfLoad_ge_of_cap hΛ0 hCap
  -- Every placed midpoint cell is nonempty (from `hNEGeo`) and in `paperRefinedCellFinset`!
  rcases hNEGeo with ⟨f₀, hf₀G⟩
  have hMidCellProps : ∀ j_mid ∈ placedMids,
      let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
      (paperRefinedCellPts hn p.R0 M_dir c₀).card ≠ 0 ∧ c₀ ∈ paperRefinedCellFinset p.R0 M_dir := fun j_mid hjM => by
    have hiPl : midSlot j_mid ∈ r.template.placedSlots := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩
    have hiNP := (r.not_isPinnedSlot_of_mem_placedSlots hiPl)
    have hIn := band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp hf₀G).2.2.2.1 (midSlot j_mid) hiNP)
    refine ⟨(Finset.card_pos.mpr ⟨f₀ (midSlot j_mid), hIn⟩).ne', ?_⟩
    have hEq := (Finset.mem_filter.mp hIn).2
    rw [← hEq, ← paperRefinedCellOfReal_eq_ofPt hn p.R0 M_dir (f₀ (midSlot j_mid))]
    exact paperRefinedCellOfReal_mem_finset p.R0 M_dir
      (div_nonneg (Nat.cast_nonneg _) hnPos.le) ((div_lt_one hnPos).mpr (Nat.cast_lt.mpr (f₀ (midSlot j_mid)).1.2))
      (div_nonneg (Nat.cast_nonneg _) hnPos.le) ((div_lt_one hnPos).mpr (Nat.cast_lt.mpr (f₀ (midSlot j_mid)).2.2))
  -- Exact bound on `pickC c₀ * (n * qSl c₀)` for every placed midpoint!
  have hPickScale : ∀ j_mid ∈ placedMids,
      let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
      let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
      let qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
      |pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)| ≤ (u₀ / ((n : ℝ) ^ 2)) * errPick ∧
      pickC c₀ * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) ≤ (1 + errPick) * (u₀ / ((n : ℝ) * c_beta)) := fun j_mid hjM => by
    set c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
    have hCP := hMidCellProps j_mid hjM
    have hPM := pickC_mul_qHat_sub_u_div_sq_le p (by omega) M_dir RB2 hcQ0 hcBetaPos hε0 hεHalf hScaleSum
      ⟨j, Nat.lt_succ_of_le hj.le⟩ hj (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hNotQ hTolHalf c₀ (hAreaAll c₀) (hBetaTotGe c₀) hCP.1
    by_cases hAct : c₀ ∈ spec.A_cur j
    · exact hPM.1 hAct
    · rcases hPM.2 hAct hCP.2 with ⟨hP0, hU0⟩
      change |pickC c₀ * _ - _ / ((n : ℝ) ^ 2)| ≤ _ ∧ pickC c₀ * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) ≤ _
      have hEqP : pickC c₀ = 0 := hP0
      rw [hEqP, hU0]; simp
  -- Bound `∑ σ, stateWt(σ) ≤ (3 * exp(conK1Post q))^D` and `(1 + errPick) * (3 * exp(conK1Post q) / (0.225 * epsDir))^D ≤ conCstatePost q`!
  have hStateWtSum : ∀ c : PaperRefinedCell p.R0,
      (∑ σ : Band1StateSig p.R0,
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c d) *
            (concreteBeta1Cell M_dir n j c d + 1)) *
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
          band1Beta0Step M_dir n j d.1 (c.band1Band d))) ≤
      (3 * Real.exp (conK1Post q)) ^ D := fun c => by
    let g : PaperBand1DirIdx p.R0 → Bool → ℝ := fun d b =>
      if b = true then
        localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c d) *
          (concreteBeta1Cell M_dir n j c d + 1)
      else band1Beta0Step M_dir n j d.1 (c.band1Band d)
    have hEqProd : ∀ σ : Band1StateSig p.R0,
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
          localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c d) *
            (concreteBeta1Cell M_dir n j c d + 1)) *
        (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
          band1Beta0Step M_dir n j d.1 (c.band1Band d)) =
        ∏ d : PaperBand1DirIdx p.R0, g d (σ d) := fun σ => by
      have hPart : (Finset.univ : Finset (PaperBand1DirIdx p.R0)) =
          (Finset.univ.filter fun d => σ d = true) ∪ (Finset.univ.filter fun d => σ d = false) := by
        ext d; simp
      have hDisjS : Disjoint (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ d = true)
          (Finset.univ.filter fun d : PaperBand1DirIdx p.R0 => σ d = false) :=
        Finset.disjoint_left.mpr fun d h1 h2 =>
          Bool.noConfusion ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_rhs => rw [hPart]
      rw [Finset.prod_union hDisjS]; congr 1
      · refine Finset.prod_congr rfl fun d hd => by dsimp [g]; rw [if_pos (Finset.mem_filter.mp hd).2]
      · refine Finset.prod_congr rfl fun d hd => by dsimp [g]; rw [if_neg (by rw [(Finset.mem_filter.mp hd).2]; decide)]
    simp_rw [hEqProd, ← Fintype.prod_sum]
    rw [show (3 * Real.exp (conK1Post q)) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (3 * Real.exp (conK1Post q)) by
      rw [Finset.prod_const, Finset.card_univ]]
    refine Finset.prod_le_prod₀ (fun d _ => Finset.sum_nonneg fun b _ => by
      dsimp [g]; split_ifs
      · exact mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one)
      · exact (Real.exp_pos _).le) fun d _ => ?_
    rw [Fintype.sum_bool]; dsimp [g]
    have hB1NN : 0 ≤ concreteBeta1Cell M_dir n j c d := by
      unfold concreteBeta1Cell band1Beta1StepGen beta1Of
      exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le
    have hB1Le1 : concreteBeta1Cell M_dir n j c d ≤ 1 := by
      unfold concreteBeta1Cell band1Beta1StepGen beta1Of
      exact real_mul_exp_neg_le_one _
    have hB0Le1 : band1Beta0Step M_dir n j d.1 (c.band1Band d) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))
    have hAmpLe : localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c d) ≤ Real.exp (conK1Post q) :=
      (localAmp_bounds (conK1Post_pos q).le (lt_of_lt_of_le zero_lt_one hLogGe1) hB1NN).2
    have hExpGe1 : 1 ≤ Real.exp (conK1Post q) := Real.one_le_exp (conK1Post_pos q).le
    have hProdLe : localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c d) *
        (concreteBeta1Cell M_dir n j c d + 1) ≤ Real.exp (conK1Post q) * 2 :=
      mul_le_mul hAmpLe (by linarith) (by linarith) (Real.exp_pos _).le
    linarith [hProdLe, hB0Le1, hExpGe1]
  have hCstateCancel : (1 + errPick) * ((3 * Real.exp (conK1Post q)) ^ D / c_beta) ≤ conCstatePost q := by
    have hDPos : 1 ≤ D := by
      have h10 : ((1 : ℤ), (0 : ℤ)) ∈ paperBand1DirFinset p.R0 := by
        unfold paperBand1DirFinset
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩⟩, Or.inl ⟨Nat.succ_le_of_lt p.R0_pos, Or.inl rfl⟩⟩
      exact Fintype.card_pos_iff.mpr ⟨⟨(1, 0), h10⟩⟩
    have hEpsPos : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
    have hBase1 : 1 ≤ 4 * Real.exp (conK1Post q) / (0.22 * p.epsDir) := by
      have hEq : p.epsDir = certEpsDir := rfl
      rw [hEq, one_le_div (by positivity)]
      have : certEpsDir ≤ 1 := by unfold certEpsDir; norm_num
      linarith [Real.one_le_exp (conK1Post_pos q).le]
    have hRat : (1 + errPick) * (3 / 0.225) ^ D ≤ (4 / 0.22) ^ D := by
      have h1 : 1 + errPick ≤ (4 / 0.22) / (3 / 0.225) := by dsimp only [errPick, c_beta, D, p]; linarith [hErrPickLe]
      have hPow : ((4 / 0.22 : ℝ) / (3 / 0.225)) ^ 1 ≤ ((4 / 0.22 : ℝ) / (3 / 0.225)) ^ D :=
        pow_le_pow_right₀ (by norm_num) hDPos
      rw [pow_one, div_pow] at hPow
      have h2 := le_trans h1 hPow
      exact (le_div_iff₀ (by positivity)).mp h2
    calc (1 + errPick) * ((3 * Real.exp (conK1Post q)) ^ D / c_beta)
        = ((1 + errPick) * (3 / 0.225) ^ D) * (Real.exp (conK1Post q) / certEpsDir) ^ D := by
          dsimp only [c_beta]; rw [mul_pow, mul_pow, div_pow]; ring
      _ ≤ (4 / 0.22) ^ D * (Real.exp (conK1Post q) / certEpsDir) ^ D :=
          mul_le_mul_of_nonneg_right hRat (by positivity)
      _ = (4 * Real.exp (conK1Post q) / (0.22 * p.epsDir)) ^ D := by
          have hEq : p.epsDir = certEpsDir := rfl; rw [hEq, ← mul_pow]; congr 1; ring
      _ ≤ (4 * Real.exp (conK1Post q) / (0.22 * p.epsDir)) ^ q.D := pow_le_pow_right₀ hBase1 hQD
  -- Bound the signed tracking terms for `promoSum` and `createSum` cleanly via `hTrack`!
  have hPromoBound :
      (if sgn then promoSum - hPro * vRef0 else -promoSum + hPro * vRef0) ≤
        hPro * (fV0 * vScEx0) + 2 * ((r.freeState1Count : ℝ) * p.Cdir / (n : ℝ)) * W0 := by
    have hProSum : hPro * vRef0 = ∑ i ∈ r.freeOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            conResVRef hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j := by
      dsimp only [hPro]; unfold conResPromoLin; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hD := conResDemoteSig_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r i hi d (Finset.mem_filter.mp hd).2 j
      rw [(hD.2.2.2.1 (hBetaPos i hi d (Finset.mem_filter.mp hd).2)).1]; ring
    have hProB1 : hPro * (fV0 * vScEx0) = ∑ i ∈ r.freeOpenSlots,
        ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            (fV0 * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j) := by
      dsimp only [hPro]; unfold conResPromoLin; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hD := conResDemoteSig_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r i hi d (Finset.mem_filter.mp hd).2 j
      rw [(hD.2.2.2.1 (hBetaPos i hi d (Finset.mem_filter.mp hd).2)).2]; ring
    have hEach : ∀ i ∈ r.freeOpenSlots, ∀ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
        (if sgn then conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) st -
            conResVRef hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j
          else -(conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) st -
            conResVRef hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j)) ≤
        conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j := fun i hi d hd => by
      have hNR : ¬ conResRetired (conResDemoteSig r i d) j st := by
        intro hRet; apply hNotRetJ; unfold conResRetired at hRet ⊢
        have hD := conResDemoteSig_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r i hi d (Finset.mem_filter.mp hd).2 j
        rcases hRet with ⟨x, hx, hxBad⟩ | hB
        · refine Or.inl ⟨Fin.cast (by unfold conResDemoteSig; rw [r.withTemplate_pathLen]) x, (hD.2.1 x).mp hx, ?_⟩
          cases r <;> exact hxBad
        · exact Or.inr (by cases r <;> exact hB)
      have hT := hTrack (conResDemoteSig r i d)
        (fun hNT => by
          have hS : sgn = false := by cases sgn <;> simp at hNT ⊢
          have hEqL : (conResDemoteSig r i d).pathLen = r.pathLen := by cases r <;> rfl
          rw [hEqL]; exact hSgnM hS) hNR
      cases sgn
      · simp only [Bool.not_false, ↓reduceIte] at hT; simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [(abs_le.mp hT).1]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hT; simp only [↓reduceIte]; exact hT
    have hCombine : (if sgn then promoSum - hPro * vRef0 else -promoSum + hPro * vRef0) ≤
        ∑ i ∈ r.freeOpenSlots, ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j := by
      have hEq : (if sgn then promoSum - hPro * vRef0 else -promoSum + hPro * vRef0) =
          ∑ i ∈ r.freeOpenSlots, ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
            band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
              (if sgn then conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) st -
                  conResVRef hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j
                else -(conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) st -
                  conResVRef hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j)) := by
        dsimp only [promoSum]; rw [hProSum]
        cases sgn <;> (simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => by ring)
      rw [hEq]; refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun d hd =>
        mul_le_mul_of_nonneg_left (hEach i hi d hd) (band1BlockTargetRate_nonneg _ _ _ _ _)
    have hWPart : (∑ i ∈ r.freeOpenSlots, ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            (2 * conResWCrit q hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j)) ≤
        2 * ((r.freeState1Count : ℝ) * p.Cdir / (n : ℝ)) * W0 := by
      have hW0NN : 0 ≤ W0 := by
        have hL := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl hj.le r
        have hM0 : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by have := egloL_pos (by omega : 2 ≤ n); positivity
        exact (pos_of_mul_pos_right (lt_of_lt_of_le hVS0 hL) hM0.le).le
      calc _ ≤ ∑ i ∈ r.freeOpenSlots, ∑ _d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
              ((p.Cdir / (n : ℝ)) * (2 * W0)) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun d hd => ?_
            have hR := band1BlockTargetRate_le_Cdir_div_n hn hM hDiv80k hMSize hnSize hj.le d ((band3RegionResCell (r.template.region i)).band1Band d)
            have hWL := (conResDemoteSig_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r i hi d (Finset.mem_filter.mp hd).2 j).2.2.2.2
            exact mul_le_mul hR (by linarith) (by
              have hVSd := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j
              have hLd := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl hj.le (conResDemoteSig r i d)
              have hM0 : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by have := egloL_pos (by omega : 2 ≤ n); positivity
              linarith [pos_of_mul_pos_right (lt_of_lt_of_le hVSd hLd) hM0.le]) (by have := p.Cdir_pos; positivity)
        _ = ((r.freeState1Count : ℝ)) * ((p.Cdir / (n : ℝ)) * (2 * W0)) := by
            unfold ConResIdx.freeState1Count; simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [← Finset.sum_mul]; push_cast; rfl
        _ = _ := by ring
    have hUnf : (∑ i ∈ r.freeOpenSlots, ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j) =
        hPro * (fV0 * vScEx0) +
        ∑ i ∈ r.freeOpenSlots, ∑ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => r.template.sig i d = true),
          band1BlockTargetRate M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) *
            (2 * conResWCrit q hn M_dir RB2 R_bdy hm D₀ (conResDemoteSig r i d) j) := by
      rw [hProB1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
      unfold conResBarrierExact; ring
    linarith
  -- Bound the signed tracking terms for `createSum` cleanly via `hTrack` + `hPickScale` + `hStateWtSum` + `hCstateCancel`!
  have hCreateBound :
      (if sgn then createSum - hCre * vRef0 else -createSum + hCre * vRef0) ≤
        hCre * (fV0 * vScEx0) +
        2 * ((r.template.placedSlots.card : ℝ) * conCstatePost q * p.uMax / (n : ℝ)) * W0 +
        2 * (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0 := by
    have hCreBi : ∀ g : Fin (2 * r.pathLen + 1) → ℝ, ∑ i ∈ r.template.placedSlots, g i = ∑ j_mid ∈ placedMids, g (midSlot j_mid) := fun g =>
      (Finset.sum_bij (fun j_mid _ => midSlot j_mid)
        (fun j_mid hjM => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩)
        (fun j₁ _ j₂ _ hEq => Fin.ext (by have := congrArg Fin.val hEq; dsimp [midSlot] at this; omega))
        (fun i hi => by
          have hOdd : i.1 % 2 = 1 := by
            have hP := (Finset.mem_filter.mp hi).2; unfold Band3PathTemplateRes.isPlaced at hP; split_ifs at hP with hO; exact hO
          refine ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          have hP := (Finset.mem_filter.mp hi).2; rwa [show i = midSlot ⟨i.1 / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp [midSlot]; omega), Band3PathTemplateRes.isPlaced_midSlot] at hP)
        (fun _ _ => rfl)).symm
    have hCreEq : hCre = ∑ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀ /
          ((n : ℝ) * concreteRhoCell n j c₀) := hCreBi _
    have hCardPl : placedMids.card = r.template.placedSlots.card := by
      have := hCreBi (fun _ => (1 : ℝ)); simp at this; exact_mod_cast this.symm
    have hPlLeM : (placedMids.card : ℝ) ≤ (p.Mstk : ℝ) := by
      have h1 : placedMids.card ≤ r.pathLen := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
      have h2 : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
      exact_mod_cast le_trans h1 h2
    have hTerm : ∀ j_mid ∈ placedMids,
        let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
        let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
        let ρ₀ := concreteRhoCell n j c₀
        (if sgn then pickC c₀ * (∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st) -
            (u₀ / ((n : ℝ) * ρ₀)) * vRef0
          else -(pickC c₀ * (∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st)) +
            (u₀ / ((n : ℝ) * ρ₀)) * vRef0) ≤
        (u₀ / ((n : ℝ) * ρ₀)) * (fV0 * vScEx0) +
        2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0 +
        2 * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0 := fun j_mid hjM => by
      set i₀ := midSlot j_mid
      set c₀ := band3RegionResCell (r.template.region i₀)
      set u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
      set ρ₀ := concreteRhoCell n j c₀
      set qHat₀ := concreteQHatGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1 j c₀
      have hPlJ : r.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
      have hi₀Pl : i₀ ∈ r.template.placedSlots := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ⟩
      have hρ0Pos : 0 < ρ₀ := hRhoPos i₀ hi₀Pl
      have hu0NN : 0 ≤ u₀ := unifiedStageCellVelGen_nonneg _ _ _ _ _
      have hu0Le : u₀ ≤ p.uMax := by
        have h1 := stage_cell_velocity_le (certStageOfStep n j) c₀
        have hU : p.uMax = 165000 := certScheduleBaseActual_uMax
        linarith [h1, hU]
      have hW0NN : 0 ≤ W0 := by
        have hL := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl hj.le r
        have hM0 : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by have := egloL_pos (by omega : 2 ≤ n); positivity
        exact (pos_of_mul_pos_right (lt_of_lt_of_le hVS0 hL) hM0.le).le
      by_cases hAct : c₀ ∈ spec.A_cur j
      · have hPropC0 := paperRefinedCell_active_properties hj hAct
        have hPickNN : 0 ≤ pickC c₀ := by dsimp [pickC]; rw [if_pos hAct]; exact div_nonneg (spec.hp0 j c₀ hAct) (Nat.cast_nonneg _)
        have hPM := hPickScale j_mid hjM
        have hChildTrack : ∀ σ : Band1StateSig p.R0,
            (if sgn then conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st -
                conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j
              else -(conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st -
                conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j)) ≤
            conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j := fun σ => by
          have hNR : ¬ conResRetired (conResUnplace r j_mid σ) j st := by
            intro hRet; apply hNotRetJ; unfold conResRetired at hRet ⊢
            have hP := conResUnplace_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r j_mid hPlJ σ j
            rcases hRet with ⟨x, hx, hxBad⟩ | hB
            · rcases Finset.mem_insert.mp ((hP.2.2.1 x).mp hx) with hEq | hxO
              · have hReg : band3RegionResCell ((conResUnplace r j_mid σ).template.region x) = c₀ := by
                  cases r with
                  | tier0 v z T | tier1 L₁ z T | tier2 L₁ L₂ T =>
                    dsimp only [conResUnplace, ConResIdx.withTemplate, ConResIdx.template] at hEq ⊢
                    rw [show x = i₀ from Fin.ext (by have hV := congrArg Fin.val hEq; dsimp only [i₀, Fin.val_cast] at hV ⊢; exact hV)]; rfl
                rw [hReg] at hxBad; rcases hxBad with hNL | hEx
                · exact absurd hPropC0.2.2.1 hNL
                · exact absurd hEx (not_lt_of_ge hPropC0.2.2.2)
              · refine Or.inl ⟨Fin.cast (by unfold conResUnplace; rw [r.withTemplate_pathLen]) x, hxO, ?_⟩
                cases r <;> exact hxBad
            · exact Or.inr (by cases r <;> exact hB)
          have hT := hTrack (conResUnplace r j_mid σ)
            (fun hNT => by
              have hS : sgn = false := by cases sgn <;> simp at hNT ⊢
              have hEqL : (conResUnplace r j_mid σ).pathLen = r.pathLen := by cases r <;> rfl
              rw [hEqL]; exact hSgnM hS) hNR
          cases sgn
          · simp only [Bool.not_false, ↓reduceIte] at hT; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(abs_le.mp hT).1]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hT; simp only [↓reduceIte]; exact hT
        have hSumRef : (∑ σ : Band1StateSig p.R0, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j) =
            ((n : ℝ) / ρ₀) * qHat₀ * vRef0 := by
          have h1 : ∀ σ, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j =
              band1SigProbStep M_dir n j c₀ σ * (((n : ℝ) / ρ₀) * concreteQSlCell hn M_dir RB2 j c₀ * vRef0) := fun σ => by
            rw [((conResUnplace_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r j_mid hPlJ σ j).2.2.2.2.2.1 hρ0Pos).1]; ring
          simp_rw [h1, ← Finset.sum_mul, sum_band1SigProbStep_eq_prod]
          dsimp only [qHat₀]; unfold concreteQHatGen concreteQSlCell band1BetaTotStep; ring
        have hSumVSc : (∑ σ : Band1StateSig p.R0, fV0 * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j) =
            ((n : ℝ) / ρ₀) * qHat₀ * (fV0 * vScEx0) := by
          have h1 : ∀ σ, fV0 * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j =
              band1SigProbStep M_dir n j c₀ σ * (((n : ℝ) / ρ₀) * concreteQSlCell hn M_dir RB2 j c₀ * (fV0 * vScEx0)) := fun σ => by
            rw [((conResUnplace_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r j_mid hPlJ σ j).2.2.2.2.2.1 hρ0Pos).2]; ring
          simp_rw [h1, ← Finset.sum_mul, sum_band1SigProbStep_eq_prod]
          dsimp only [qHat₀]; unfold concreteQHatGen concreteQSlCell band1BetaTotStep; ring
        have hSumW : pickC c₀ * (∑ σ : Band1StateSig p.R0, 2 * conResWCrit q hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j) ≤
            2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0 := by
          have hAmp1 : 1 ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1) := by
            have hLA1 : 1 ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ :=
              (localAmp_bounds (conK1Post_pos q).le (lt_of_lt_of_le zero_lt_one hLogGe1) hρ0Pos.le).1
            calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
              _ ≤ localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1) :=
                  mul_le_mul hLA1 (by linarith) zero_le_one (le_trans zero_le_one hLA1)
          have hEachW : ∀ σ : Band1StateSig p.R0,
              conResWCrit q hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j =
              ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
                (((∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                    band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) /
                  (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) * W0 := fun σ =>
            (conResUnplace_props (RB2 := RB2) (R_bdy := R_bdy) q hn hm r j_mid hPlJ σ j).2.2.2.2.2.2
          simp_rw [hEachW]
          have hFact : pickC c₀ * (∑ σ : Band1StateSig p.R0, 2 * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
                (((∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                    band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) /
                  (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) * W0)) =
              2 * (pickC c₀ * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀)) *
                ((∑ σ : Band1StateSig p.R0,
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                    band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) /
                  (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) * W0 := by
            have hPull : ∀ σ : Band1StateSig p.R0,
                2 * (((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
                  (((∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                      localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                    (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                      band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) /
                    (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) * W0) =
                (2 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * W0 /
                  (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) *
                ((∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
                    localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
                  (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
                    band1Beta0Step M_dir n j d.1 (c₀.band1Band d))) := fun σ => by ring
            simp_rw [hPull, ← Finset.mul_sum]; ring
          rw [hFact]
          set S_wt : ℝ := ∑ σ : Band1StateSig p.R0,
            (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = true),
              localAmp (conK1Post q) (Real.log (n : ℝ)) (concreteBeta1Cell M_dir n j c₀ d) * (concreteBeta1Cell M_dir n j c₀ d + 1)) *
            (∏ d ∈ Finset.univ.filter (fun d : PaperBand1DirIdx p.R0 => σ d = false),
              band1Beta0Step M_dir n j d.1 (c₀.band1Band d))
          have hS_wt0 : 0 ≤ S_wt := Finset.sum_nonneg fun _ _ => mul_nonneg
            (Finset.prod_nonneg fun _ _ => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg (by unfold concreteBeta1Cell band1Beta1StepGen beta1Of; exact mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le) zero_le_one))
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
          have hSW : S_wt ≤ (3 * Real.exp (conK1Post q)) ^ D := hStateWtSum c₀
          have hDiv1 : S_wt / (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1)) ≤
              (3 * Real.exp (conK1Post q)) ^ D :=
            le_trans (div_le_self hS_wt0 hAmp1) hSW
          have hM1 : pickC c₀ * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) *
              (S_wt / (localAmp (conK1Post q) (Real.log (n : ℝ)) ρ₀ * (ρ₀ + 1))) ≤
              ((1 + errPick) * (u₀ / ((n : ℝ) * c_beta))) * (3 * Real.exp (conK1Post q)) ^ D :=
            mul_le_mul hPM.2 hDiv1 (div_nonneg hS_wt0 (by linarith))
              (mul_nonneg (add_nonneg zero_le_one hErrPick0) (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (mul_nonneg hnPos.le hcBetaPos.le)))
          have hM2 : ((1 + errPick) * (u₀ / ((n : ℝ) * c_beta))) * (3 * Real.exp (conK1Post q)) ^ D ≤
              conCstatePost q * p.uMax / (n : ℝ) := by
            have hEq : ((1 + errPick) * (u₀ / ((n : ℝ) * c_beta))) * (3 * Real.exp (conK1Post q)) ^ D =
                ((1 + errPick) * ((3 * Real.exp (conK1Post q)) ^ D / c_beta)) * (u₀ / (n : ℝ)) := by ring
            rw [hEq]
            calc _ ≤ conCstatePost q * (p.uMax / (n : ℝ)) :=
                  mul_le_mul hCstateCancel (div_le_div_of_nonneg_right hu0Le hnPos.le) (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) hnPos.le) (conCstatePost_pos q).le
              _ = conCstatePost q * p.uMax / (n : ℝ) := by ring
          have hM12 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hM1 hM2) (by norm_num : (0 : ℝ) ≤ 2)) hW0NN
          simpa only [mul_assoc] using hM12
        -- Combine `vRef`, `fV * vScEx`, `2 * W_crit`, and `pickMatch` error!
        have hPickErrBound : |(pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (vRef0 + fV0 * vScEx0)| ≤
            2 * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0 := by
          have hInvR := inv_rho_mul_vScaleExact_le_wCrit (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi hj.le r i₀ hi₀Pl hρ0Pos
          have hRefLe : vRef0 ≤ vScEx0 := (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).2
          have hRef0NN : 0 ≤ vRef0 := (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).1
          have hFV1 : fV0 ≤ 1 := Real.rpow_le_one (egloEClock_pos p n j).le (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.2 (by norm_num)
          have hFV0 : 0 ≤ fV0 := Real.rpow_nonneg (egloEClock_pos p n j).le _
          have hFVSc : fV0 * vScEx0 ≤ 1 * vScEx0 := mul_le_mul_of_nonneg_right hFV1 (le_trans hRef0NN hRefLe)
          have hSum2 : vRef0 + fV0 * vScEx0 ≤ 2 * vScEx0 := by linarith [hRefLe, hFVSc]
          have hVSumNN : 0 ≤ vRef0 + fV0 * vScEx0 := add_nonneg hRef0NN (mul_nonneg hFV0 (le_trans hRef0NN hRefLe))
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hnPos.le hρ0Pos.le), abs_of_nonneg hVSumNN]
          calc |pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)| * ((n : ℝ) / ρ₀) * (vRef0 + fV0 * vScEx0)
              ≤ ((u₀ / ((n : ℝ) ^ 2)) * errPick) * ((n : ℝ) / ρ₀) * (2 * vScEx0) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hPM.1 (div_nonneg hnPos.le hρ0Pos.le)) hSum2 hVSumNN
                  (mul_nonneg (mul_nonneg (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (sq_nonneg _)) hErrPick0) (div_nonneg hnPos.le hρ0Pos.le))
            _ = 2 * (u₀ / (n : ℝ)) * errPick * ((1 / ρ₀) * vScEx0) := by field_simp [hnPos.ne', hρ0Pos.ne'] <;> ring
            _ ≤ 2 * (p.uMax / (n : ℝ)) * errPick * (((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu0Le hnPos.le) (by norm_num)) hErrPick0)
                  hInvR (mul_nonneg (div_nonneg zero_le_one hρ0Pos.le) (le_trans hRef0NN hRefLe))
                  (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hUmaxPos.le hnPos.le)) hErrPick0)
            _ = _ := by ring
        have hPickErrSplit : |(pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * vRef0| +
            |(pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (fV0 * vScEx0)| ≤
            2 * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0 := by
          have hRef0NN : 0 ≤ vRef0 := (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).1
          have hFVN : 0 ≤ fV0 * vScEx0 := mul_nonneg (Real.rpow_nonneg (egloEClock_pos p n j).le _)
            (le_trans hRef0NN (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).2)
          have hEq : |(pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * vRef0| +
              |(pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (fV0 * vScEx0)| =
              |(pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (vRef0 + fV0 * vScEx0)| := by
            simp only [abs_mul, abs_of_nonneg hRef0NN, abs_of_nonneg hFVN, abs_of_nonneg (add_nonneg hRef0NN hFVN)]; ring
          rw [hEq]; exact hPickErrBound
        have hSignStep : (if sgn then pickC c₀ * (∑ σ, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st) -
              pickC c₀ * (∑ σ, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j)
            else -(pickC c₀ * (∑ σ, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st)) +
              pickC c₀ * (∑ σ, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j)) ≤
            pickC c₀ * (∑ σ, conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j) := by
          have hLHS : (if sgn then pickC c₀ * (∑ σ, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st) -
                pickC c₀ * (∑ σ, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j)
              else -(pickC c₀ * (∑ σ, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st)) +
                pickC c₀ * (∑ σ, conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j)) =
              pickC c₀ * ∑ σ, (if sgn then conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st -
                  conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j
                else -(conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st -
                  conResVRef hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j)) := by
            cases sgn
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_neg_distrib]
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
            · simp only [↓reduceIte, Finset.mul_sum]
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
          rw [hLHS]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hChildTrack σ) hPickNN
        have hBarExp : pickC c₀ * (∑ σ, conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j) =
            pickC c₀ * (((n : ℝ) / ρ₀) * qHat₀ * (fV0 * vScEx0)) +
            pickC c₀ * (∑ σ, 2 * conResWCrit q hn M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) j) := by
          rw [← hSumVSc, ← mul_add, ← Finset.sum_add_distrib]; rfl
        have hId1 : pickC c₀ * (((n : ℝ) / ρ₀) * qHat₀ * vRef0) - (u₀ / ((n : ℝ) * ρ₀)) * vRef0 =
            (pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * vRef0 := by field_simp [hnPos.ne', hρ0Pos.ne'] <;> ring
        have hId2 : pickC c₀ * (((n : ℝ) / ρ₀) * qHat₀ * (fV0 * vScEx0)) - (u₀ / ((n : ℝ) * ρ₀)) * (fV0 * vScEx0) =
            (pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (fV0 * vScEx0) := by field_simp [hnPos.ne', hρ0Pos.ne'] <;> ring
        rw [hSumRef] at hSignStep
        have hA1 := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hPickErrSplit))
        have hA2 := (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hPickErrSplit))
        have hComb1 : |(pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * vRef0| +
            |(pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (fV0 * vScEx0)| ≥
            (if sgn then pickC c₀ * (((n : ℝ) / ρ₀) * qHat₀ * vRef0) - (u₀ / ((n : ℝ) * ρ₀)) * vRef0
              else -(pickC c₀ * (((n : ℝ) / ρ₀) * qHat₀ * vRef0) - (u₀ / ((n : ℝ) * ρ₀)) * vRef0)) +
            (pickC c₀ * (((n : ℝ) / ρ₀) * qHat₀ * (fV0 * vScEx0)) - (u₀ / ((n : ℝ) * ρ₀)) * (fV0 * vScEx0)) := by
          rw [hId1, hId2]; cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · linarith [neg_le_abs ((pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * vRef0),
                      le_abs_self ((pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (fV0 * vScEx0))]
          · linarith [le_abs_self ((pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * vRef0),
                      le_abs_self ((pickC c₀ * qHat₀ - u₀ / ((n : ℝ) ^ 2)) * ((n : ℝ) / ρ₀) * (fV0 * vScEx0))]
        cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hSignStep hComb1 ⊢ <;> linarith
      · -- Inactive cell `c₀ ∉ spec.A_cur j`: `pickC c₀ = 0` AND `u₀ = 0`!
        have hCP := hMidCellProps j_mid hjM
        have hPM := pickC_mul_qHat_sub_u_div_sq_le p (by omega) M_dir RB2 hcQ0 hcBetaPos hε0 hεHalf hScaleSum
          ⟨j, Nat.lt_succ_of_le hj.le⟩ hj (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hNotQ hTolHalf c₀ (hAreaAll c₀) (hBetaTotGe c₀) hCP.1
        rcases hPM.2 hAct hCP.2 with ⟨hP0, hU0⟩
        have hEqP : pickC c₀ = 0 := hP0
        have hEqU : u₀ = 0 := hU0
        change (if sgn then pickC c₀ * (∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st) -
              (u₀ / ((n : ℝ) * ρ₀)) * vRef0
            else -(pickC c₀ * (∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st)) +
              (u₀ / ((n : ℝ) * ρ₀)) * vRef0) ≤
            (u₀ / ((n : ℝ) * ρ₀)) * (fV0 * vScEx0) +
            2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0 +
            2 * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0
        rw [hEqP, hEqU]; simp only [zero_mul, zero_div, sub_self, neg_zero, zero_add, add_zero, ite_self]
        have hLP := egloL_pos (by omega : 2 ≤ n); have hEP := egloEClock_pos p n j
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (conCstatePost_pos q).le hUmaxPos.le) hnPos.le)) hW0NN)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hUmaxPos.le hnPos.le)) hErrPick0) (div_nonneg (pow_nonneg hLP.le _) hEP.le)) hW0NN)
    have hEqLHS : (if sgn then createSum - hCre * vRef0 else -createSum + hCre * vRef0) =
        ∑ j_mid ∈ placedMids,
          let c₀ := band3RegionResCell (r.template.region (midSlot j_mid))
          let u₀ := unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀
          let ρ₀ := concreteRhoCell n j c₀
          (if sgn then pickC c₀ * (∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st) -
              (u₀ / ((n : ℝ) * ρ₀)) * vRef0
            else -(pickC c₀ * (∑ σ : Band1StateSig p.R0, conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ (conResUnplace r j_mid σ) st)) +
              (u₀ / ((n : ℝ) * ρ₀)) * vRef0) := by
      dsimp only [createSum]; rw [hCreEq, Finset.sum_mul]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      · simp only [↓reduceIte, ← Finset.sum_sub_distrib]
    rw [hEqLHS]
    calc _ ≤ ∑ j_mid ∈ placedMids,
            ((unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j)
                (band3RegionResCell (r.template.region (midSlot j_mid))) /
              ((n : ℝ) * concreteRhoCell n j (band3RegionResCell (r.template.region (midSlot j_mid))))) * (fV0 * vScEx0) +
             2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0 +
             2 * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0) := Finset.sum_le_sum hTerm
      _ = hCre * (fV0 * vScEx0) +
          (placedMids.card : ℝ) * (2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0) +
          (placedMids.card : ℝ) * (2 * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← hCreEq, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ _ := by
          rw [hCardPl]
          have hLP := egloL_pos (by omega : 2 ≤ n); have hEP := egloEClock_pos p n j
          have hErrNN : 0 ≤ 2 * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0 :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hUmaxPos.le hnPos.le)) hErrPick0)
              (div_nonneg (pow_nonneg hLP.le _) hEP.le)) hW0NN
          have hM3 := mul_le_mul_of_nonneg_right hPlLeM hErrNN
          rw [hCardPl] at hM3
          have hEqA : (r.template.placedSlots.card : ℝ) * (2 * (conCstatePost q * p.uMax / (n : ℝ)) * W0) =
              2 * ((r.template.placedSlots.card : ℝ) * conCstatePost q * p.uMax / (n : ℝ)) * W0 := by ring
          have hEqB : (p.Mstk : ℝ) * (2 * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0) =
              2 * (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0 := by ring
          linarith [hM3, hEqA, hEqB]
  -- Bound the creation drift error (both `sgn = true` via `_upper` and `sgn = false` via `_lower`)!
  have hCreateErr :
      (if sgn then μ.condExp ℱ j (fun ω' => ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
            (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω - createSum
        else -(μ.condExp ℱ j (fun ω' => ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
            (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω) + createSum) ≤
      (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
        ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) * vSc0 := by
    have hmLeK : (m : ℝ) ≤ (K_op : ℝ) := by
      have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
      exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; (try dsimp [K_op, p] at *); omega)
    have hPlLeM : (placedMids.card : ℝ) ≤ (p.Mstk : ℝ) := by
      have h1 : placedMids.card ≤ r.pathLen := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin])
      have h2 : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
      exact_mod_cast le_trans h1 h2
    have hPickLe : ∀ j_mid ∈ placedMids,
        pickC (band3RegionResCell (r.template.region (midSlot j_mid))) *
          ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region (midSlot j_mid)))) ≤
        (1 + errPick) * (p.uMax / ((n : ℝ) * c_beta)) := fun j_mid hjM => by
      have hPM := (hPickScale j_mid hjM).2
      have huLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j)
          (band3RegionResCell (r.template.region (midSlot j_mid))) ≤ p.uMax := by
        have h1 := stage_cell_velocity_le (certStageOfStep n j) (band3RegionResCell (r.template.region (midSlot j_mid)))
        have hU : p.uMax = 165000 := certScheduleBaseActual_uMax
        linarith [h1, hU]
      exact le_trans hPM (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right huLe (mul_nonneg hnPos.le hcBetaPos.le))
        (add_nonneg zero_le_one hErrPick0))
    cases hS : sgn
    · -- `sgn = false`: `3 * p.Maux + 4 ≤ r.pathLen`, use `conRes_oneStep_create_drift_lower`!
      subst hS; have hrLen : 3 * p.Maux + 4 ≤ r.pathLen := hSgnM rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hLo := conRes_oneStep_create_drift_lower q hn8 hR0RB2 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
        hMLo hMHi hj hCstk1 hCcon hR1NN hPthinNN ω hProb hNotAb hDisj hNonempty hR1Le (fun u hu => (hSlAll u hu).2.2.2)
        hHS hStk1 hPreExt hNotHaz hConAll hQSlLo hMomMicro hMomBdy r hrLen hNotRetJ
      have hSumB : (∑ j_mid ∈ placedMids,
            pickC (band3RegionResCell (r.template.region (midSlot j_mid))) *
              ((m : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (m : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) *
              ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region (midSlot j_mid)))) * vSc0) ≤
          (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
            ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) * vSc0 := by
        have hDRP0 : 0 ≤ (D : ℝ) * R1_max + P_thin_max := add_nonneg (mul_nonneg (Nat.cast_nonneg D) hR1NN) hPthinNN
        have hPowC0 : 0 ≤ (2 : ℝ) ^ (D * K_op) * C_con := mul_nonneg (pow_nonneg (by norm_num) _) hCcon
        have hFac0L : 0 ≤ (m : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (m : ℝ) * C_selfGB * (1 / (RB2 : ℝ)) :=
          add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hDRP0) hPowC0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hCself0) (div_nonneg zero_le_one hRB2Pos.le))
        have hFac0R : 0 ≤ (K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ)) :=
          add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) hDRP0) hPowC0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) hCself0) (div_nonneg zero_le_one hRB2Pos.le))
        have hPickR0 : 0 ≤ (1 + errPick) * (p.uMax / ((n : ℝ) * c_beta)) :=
          mul_nonneg (add_nonneg zero_le_one hErrPick0) (div_nonneg hUmaxPos.le (mul_nonneg hnPos.le hcBetaPos.le))
        have hFacLe : (m : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (m : ℝ) * C_selfGB * (1 / (RB2 : ℝ)) ≤
            (K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmLeK hDRP0) hPowC0)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmLeK hCself0) (div_nonneg zero_le_one hRB2Pos.le))
        calc _ ≤ ∑ _j ∈ placedMids, ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
                ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) * vSc0 := by
              refine Finset.sum_le_sum fun j_mid hjM => ?_
              have hP := hPickLe j_mid hjM
              have hM1 := mul_le_mul hP hFacLe hFac0L hPickR0
              have hM2 := mul_le_mul_of_nonneg_right hM1 hVS0.le
              have hEqL : ∀ a b c d : ℝ, a * b * c * d = (a * c) * b * d := fun _ _ _ _ => by ring
              rw [hEqL]; exact hM2
          _ = (placedMids.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (p.Mstk : ℝ) * _ := mul_le_mul_of_nonneg_right hPlLeM (mul_nonneg (mul_nonneg hPickR0 hFac0R) hVS0.le)
          _ = _ := by ring
      dsimp only at hLo; dsimp only [createSum, K_op, vSc0] at hSumB ⊢; linarith [hLo, hSumB]
    · -- `sgn = true`: all `M ∈ [p.Maux, p.Mstk]`, use `conRes_oneStep_create_drift_upper`!
      subst hS; simp only [↓reduceIte]
      have hUp := conRes_oneStep_create_drift_upper q hn8 hm hMLo hMHi hj hCcon hR1NN ω hProb hNotAb hDisj hNonempty hR1Le hConSame r hNotRetJ
      have hSumB : (∑ j_mid ∈ placedMids,
            pickC (band3RegionResCell (r.template.region (midSlot j_mid))) * ((m : ℝ) * (D : ℝ) * R1_max) *
              ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region (midSlot j_mid)))) * vSc0)) ≤
          (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
            ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) * vSc0 := by
        have hDRP0 : 0 ≤ (D : ℝ) * R1_max + P_thin_max := add_nonneg (mul_nonneg (Nat.cast_nonneg D) hR1NN) hPthinNN
        have hPowC0 : 0 ≤ (2 : ℝ) ^ (D * K_op) * C_con := mul_nonneg (pow_nonneg (by norm_num) _) hCcon
        have hFac0R : 0 ≤ (K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ)) :=
          add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) hDRP0) hPowC0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) hCself0) (div_nonneg zero_le_one hRB2Pos.le))
        have hPickR0 : 0 ≤ (1 + errPick) * (p.uMax / ((n : ℝ) * c_beta)) :=
          mul_nonneg (add_nonneg zero_le_one hErrPick0) (div_nonneg hUmaxPos.le (mul_nonneg hnPos.le hcBetaPos.le))
        have hPowLe : (2 : ℝ) ^ (D * (2 * M + 1)) ≤ (2 : ℝ) ^ (D * K_op) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))
        have hFacLe : ((m : ℝ) * (D : ℝ) * R1_max) * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con) ≤
            (K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ)) := by
          have h1 : (m : ℝ) * (D : ℝ) * R1_max ≤ (K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) := by
            simpa only [mul_assoc] using mul_le_mul hmLeK (by linarith : (D : ℝ) * R1_max ≤ (D : ℝ) * R1_max + P_thin_max)
              (mul_nonneg (Nat.cast_nonneg D) hR1NN) (Nat.cast_nonneg K_op)
          have h2 := mul_le_mul h1 (mul_le_mul_of_nonneg_right hPowLe hCcon) (mul_nonneg (pow_nonneg (by norm_num) _) hCcon) (mul_nonneg (Nat.cast_nonneg K_op) hDRP0)
          linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) hCself0) (div_nonneg zero_le_one hRB2Pos.le)]
        calc _ ≤ ∑ _j ∈ placedMids, ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
                ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) * vSc0 := by
              refine Finset.sum_le_sum fun j_mid hjM => ?_
              have hP := hPickLe j_mid hjM
              have hM1 := mul_le_mul hP hFacLe (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg D)) hR1NN) (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)) hPickR0
              have hM2 := mul_le_mul_of_nonneg_right hM1 hVS0.le
              have hEqL : ∀ a b c d e : ℝ, a * b * (c * d * e) = (a * d) * (b * c) * e := fun _ _ _ _ _ => by ring
              rw [hEqL]; exact hM2
          _ = (placedMids.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (p.Mstk : ℝ) * _ := mul_le_mul_of_nonneg_right hPlLeM (mul_nonneg (mul_nonneg hPickR0 hFac0R) hVS0.le)
          _ = _ := by ring
      dsimp only at hUp; dsimp only [createSum, vSc0] at hSumB ⊢; linarith [hUp, hSumB]
  -- Assemble the complete `E[ΔZ_j | ℱ_j]` bound and close with `conRes_two_regime_drift_nonpos`!!
  set ΔV : ℝ := if sgn then conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st - vRef0 else -(conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st - vRef0)
  have hCritΔV : fV0 * vScEx0 + W0 < ΔV := by
    have hGeq : liftPrefixProc Z () j ω = ΔV - (fV0 * vScEx0 + 2 * W0) := by
      rw [hZEqG]; dsimp only [G, ΔV, fV0, vScEx0, W0]; unfold conResPostRawG conResBarrierExact; cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    linarith [hZLo]
  have hExitNeg : (-hExit) * ΔV ≤ -(hExit * (fV0 * vScEx0)) - hExit * W0 := by
    have hM := mul_le_mul_of_nonneg_left hCritΔV.le hHExitB.1
    have hEq : hExit * (fV0 * vScEx0 + W0) = hExit * (fV0 * vScEx0) + hExit * W0 := by ring
    have hEq2 : (-hExit) * ΔV = -(hExit * ΔV) := by ring
    linarith [hM, hEq, hEq2]
  have hExitW : hExit * W0 ≤ ((m : ℝ) * conPsiEff * Real.log (n : ℝ) / (n : ℝ)) * W0 := by
    have hW0NN : 0 ≤ W0 := by
      have hL := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl hj.le r
      have hM0 : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by have := egloL_pos (by omega : 2 ≤ n); positivity
      exact (pos_of_mul_pos_right (lt_of_lt_of_le hVS0 hL) hM0.le).le
    have h1 := mul_le_mul_of_nonneg_right hHExitB.2 hW0NN
    have hEq : (m : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) * W0 = ((m : ℝ) * conPsiEff * Real.log (n : ℝ) / (n : ℝ)) * W0 := by ring
    linarith
  -- Bound `m * δ_B3_max * conResRawCount r st ≤ (2 * K_op * δ_B3_max) * vScEx0 + (2 * K_op * δ_B3_max) * W0`!
  have hVRawLe : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st ≤ 2 * vScEx0 + 2 * W0 := by
    have hTr := hTrack r (fun hNT => hSgnM (by cases sgn <;> simp at hNT ⊢)) hNotRetJ
    have hUp : conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st - vRef0 ≤ conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j := by
      cases sgn
      · simp only [Bool.not_false, ↓reduceIte] at hTr; exact (abs_le.mp hTr).2
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTr; exact hTr
    have hRefLe : vRef0 ≤ vScEx0 := (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).2
    have hRefNN : 0 ≤ vRef0 := (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).1
    have hFV1 : fV0 ≤ 1 := Real.rpow_le_one (egloEClock_pos p n j).le (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.2 (by norm_num)
    have hFVSc : fV0 * vScEx0 ≤ 1 * vScEx0 := mul_le_mul_of_nonneg_right hFV1 (le_trans hRefNN hRefLe)
    unfold conResBarrierExact at hUp; linarith [hUp, hRefLe, hFVSc]
  have hmLeK : (m : ℝ) ≤ (K_op : ℝ) := by
    have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
    exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; (try dsimp [K_op, p] at *); omega)
  have hB3Bound : (m : ℝ) * δ_B3_max * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st ≤
      (2 * (K_op : ℝ) * δ_B3_max) * vScEx0 + (2 * (K_op : ℝ) * δ_B3_max) * W0 := by
    have hV0NN : 0 ≤ conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st := by
      unfold conResRawCount band3PathCountRes; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h1 := mul_le_mul_of_nonneg_left hVRawLe (mul_nonneg (Nat.cast_nonneg m) hδB3NN)
    have h2 : (m : ℝ) * δ_B3_max * (2 * vScEx0 + 2 * W0) ≤ (K_op : ℝ) * δ_B3_max * (2 * vScEx0 + 2 * W0) := by
      have hRef0 := conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j
      have hW0NN : 0 ≤ W0 := by
        have hL := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl hj.le r
        have hM0 : 0 < (egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4) := by have := egloL_pos (by omega : 2 ≤ n); positivity
        exact (pos_of_mul_pos_right (lt_of_lt_of_le hVS0 hL) hM0.le).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmLeK hδB3NN) (by linarith [le_trans hRef0.1 hRef0.2])
    have hEqB3 : (K_op : ℝ) * δ_B3_max * (2 * vScEx0 + 2 * W0) = (2 * (K_op : ℝ) * δ_B3_max) * vScEx0 + (2 * (K_op : ℝ) * δ_B3_max) * W0 := by ring
    linarith [h1, h2, hEqB3]
  -- Bound `E[G(j + 1) - G(j) | ℱ_j]` directly!
  have hCondG : μ.condExp ℱ j (fun ω' => G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st) ω =
      (if sgn then μ.condExp ℱ j (fun ω' => conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st) ω - (vRef1 - vRef0)
        else -(μ.condExp ℱ j (fun ω' => conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st) ω - (vRef1 - vRef0))) -
      (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j) := by
    have hC1 := μ.condExp_const ℱ j (-(vRef1 - vRef0) - (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j)) ω hFib
    have hC2 := μ.condExp_const ℱ j ((vRef1 - vRef0) - (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j)) ω hFib
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hFun : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) =>
            G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st) =
          fun ω' => (-1 : ℝ) * (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st) +
            ((vRef1 - vRef0) - (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j)) := by
        funext ω'; dsimp only [G]; unfold conResPostRawG; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      rw [hFun, μ.condExp_add ℱ j, μ.condExp_const_mul ℱ j, hC2]; ring
    · simp only [↓reduceIte]
      have hFun : (fun (ω' : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n p.R0)) =>
            G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st) =
          fun ω' => (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st) +
            (-(vRef1 - vRef0) - (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j)) := by
        funext ω'; dsimp only [G]; unfold conResPostRawG; simp only [↓reduceIte]; ring
      rw [hFun, μ.condExp_add ℱ j, hC1]; ring
  -- Apply `conRes_two_regime_drift_nonpos` with `remF := (2 * K_op * δ_B3_max) * vScEx0` and `remW := (conK2Post q / n) * W0`!
  have hW0Eq : W0 = (conBeta0Inv * conResPostGV q r j) * vScEx0 := by
    dsimp only [W0, vScEx0]; unfold conResWCrit
    rw [conResPostGVVScaleExact_eq_mul q hn M_dir RB2 R_bdy hm D₀ M r j hRhoPos hBetaPos]; ring
  have hDrift := conRes_two_regime_drift_nonpos q
    (eV := r.template.placedSlots.card) (oV := m) (s1V := r.freeState1Count)
    (conRes_fac_le_Mfac q hQD hMHi r)
    (by
      have h1 : m ≤ 2 * p.Mstk + 1 := by
        have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
        exact le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; (try dsimp [K_op, p] at *); omega)
      have hD1 : 1 ≤ q.D := by
        have h10 : ((1 : ℤ), (0 : ℤ)) ∈ paperBand1DirFinset p.R0 := by
          unfold paperBand1DirFinset
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩⟩, Or.inl ⟨Nat.succ_le_of_lt p.R0_pos, Or.inl rfl⟩⟩
        exact le_trans (Fintype.card_pos_iff.mpr ⟨⟨(1, 0), h10⟩⟩) hQD
      unfold ScheduleBase.DEMParams.Mfac
      exact le_trans h1 (le_trans (by omega : 2 * p.Mstk + 1 ≤ 3 * (p.Mstk + 2))
        (Nat.mul_le_mul_right (p.Mstk + 2) (by omega : 3 ≤ 2 * q.D + 1))))
    (fV := fV0) (vScaleExact := vScEx0) (gEff := conBeta0Inv * conResPostGV q r j)
    (ln_n := Real.log (n : ℝ)) (θLogDeriv := θLogDeriv)
    (remF := (2 * (K_op : ℝ) * δ_B3_max) * vScEx0)
    (remW := (conK2Post q / (n : ℝ)) * W0)
    (nR := (n : ℝ)) hnPos (Real.rpow_nonneg (egloEClock_pos p n j).le _)
    (le_trans (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).1 (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).2)
    (mul_nonneg conBeta0Inv_pos.le (by
      unfold conResPostGV
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (egloEClock_pos p n j).le (Real.rpow_nonneg (egloL_pos (by omega)).le _)) (Real.exp_pos _).le)
        (Finset.prod_nonneg fun i hi => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg zero_le_one (div_nonneg zero_le_one (hRhoPos i hi).le))))
        (Finset.prod_nonneg fun i hi => Finset.prod_nonneg fun d hd => mul_nonneg (localAmp_pos _ _ _).le (add_nonneg zero_le_one (div_nonneg zero_le_one (hBetaPos i hi d (Finset.mem_filter.mp hd).2).le)))))
    hLogGe1 hθ0
    (by
      have hv0 := le_trans (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).1 (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r j).2
      have h1 := mul_le_mul_of_nonneg_right hSmallRemF hv0
      dsimp only [fV0]; exact h1)
    (by rw [← hW0Eq])
    hRegime
  -- Convert `vSc0` terms into `W0` via `conResVScale_le_wCrit_mul` and match `hSmallRemW`!
  have hVStoW := conResVScale_le_wCrit_mul (RB2 := RB2) (R_bdy := R_bdy) q (by omega) hM hDiv80k hMSize hnSize hm hMHi le_rfl hj.le r
  have hStayErrLe :
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0) * ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) +
      (((m : ℝ) ^ 2) * (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * vSc0) *
        ((m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + hExit + (m : ℝ) * (D : ℝ) * R1_max) ≤
      ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
       ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
         ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max)) * vSc0 := by
    have hDmLe : (max 1 Dm : ℝ) ≤ (max 1 Dm_max : ℝ) := by
      have hmNat : m ≤ K_op := by
        have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
        exact le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; (try dsimp [K_op, p] at *); omega)
      exact_mod_cast max_le_max le_rfl (Nat.add_le_add (Nat.mul_le_mul_right D hmNat) hmNat)
    have hP1 : (2 : ℝ) ^ (D * (2 * M + 1)) ≤ (2 : ℝ) ^ (D * K_op) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))
    have hP2 : C_w ^ M ≤ C_w ^ p.Mstk := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi
    have hT1 : (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) ≤
        (2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hP1 hCcon)
        (add_le_add (mul_le_mul_of_nonneg_right hmLeK (mul_nonneg hHslNN hPthinNN))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 _)) hDmLe 3) (by norm_num)) hPairCap0))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hHslNN hPthinNN))
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_trans zero_le_one (le_max_left 1 _)) 3)) hPairCap0))
        (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
    have hDRHP0 : 0 ≤ (D : ℝ) * R1_max + H_sl_max + P_thin_max :=
      add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg D) hR1NN) hHslNN) hPthinNN
    have hT2 : ((m : ℝ) ^ 2) * (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
          ((m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + hExit + (m : ℝ) * (D : ℝ) * R1_max) ≤
        ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
          ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hmLeK 2)
            (mul_le_mul_of_nonneg_left hP2 (by norm_num))
            (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)) (sq_nonneg _))
          (Real.rpow_nonneg hnPos.le _))
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hmLeK hDRHP0)
          (le_trans hHExitB.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmLeK (by linarith [conPsiEff_ge_two])) (div_nonneg hLogNN hnPos.le))))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmLeK (Nat.cast_nonneg D)) hR1NN))
        (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg m) hDRHP0) hHExitB.1) (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg D)) hR1NN))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCw0 _))) (Real.rpow_nonneg hnPos.le _))
    have hM := mul_le_mul_of_nonneg_right (add_le_add hT1 hT2) hVS0.le
    have hEqL : ∀ a b c d v : ℝ, (a * v) * b + (c * v) * d = (a * b + c * d) * v := fun _ _ _ _ _ => by ring
    rw [hEqL]; exact hM
  have hAllRemW :
      (2 * (K_op : ℝ) * δ_B3_max) * W0 +
      ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
       ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
         ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) +
       (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
         ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) +
       2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
       2 * (p_col_max + 1 / Q_min) * C_G) * vSc0 +
      C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * W0 +
      2 * (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0 ≤
      (conK2Post q / (n : ℝ)) * W0 := by
    have hCoeff0 : 0 ≤ ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
       ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
         ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) +
       (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
         ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) +
       2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
       2 * (p_col_max + 1 / Q_min) * C_G) := by
      have h1 : 0 ≤ (2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) :=
        mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg K_op) (mul_nonneg hHslNN hPthinNN)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_trans zero_le_one (le_max_left 1 _)) 3)) hPairCap0))
      have h2 : 0 ≤ ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
          ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCw0 _))) (Real.rpow_nonneg hnPos.le _))
          (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg K_op) (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg D) hR1NN) hHslNN) hPthinNN))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) (by linarith [conPsiEff_ge_two])) (div_nonneg hLogNN hnPos.le)))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) (Nat.cast_nonneg D)) hR1NN))
      have h3 : 0 ≤ (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
          ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg zero_le_one hErrPick0) (div_nonneg hUmaxPos.le (mul_nonneg hnPos.le hcBetaPos.le))))
          (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) (add_nonneg (mul_nonneg (Nat.cast_nonneg D) hR1NN) hPthinNN)) (mul_nonneg (pow_nonneg (by norm_num) _) hCcon))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) hCself0) (div_nonneg zero_le_one hRB2Pos.le)))
      have h4 : 0 ≤ 2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) hCstep0) (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have h5 : 0 ≤ 2 * (p_col_max + 1 / Q_min) * C_G :=
        mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hColNN (div_nonneg zero_le_one hQPos.le))) hCG0_val
      linarith
    have hSubW := mul_le_mul_of_nonneg_left hVStoW hCoeff0
    have hSmallRemW' :
        2 * (K_op : ℝ) * δ_B3_max +
        ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap) +
         ((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
           ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max) +
         (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
           ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) +
         2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
         2 * (p_col_max + 1 / Q_min) * C_G) * ((egloL n) ^ (3 * q.Mfac) * (n : ℝ) ^ (p.eta1 / 4)) +
        C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) +
        2 * (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) ≤
        conK2Post q / (n : ℝ) := hSmallRemW
    have hMul := mul_le_mul_of_nonneg_right hSmallRemW' hW0NN
    have hDistW : ∀ a b l c d w : ℝ, (a + b * l + c + d) * w = a * w + b * (l * w) + c * w + d * w :=
      fun _ _ _ _ _ _ => by ring
    rw [hDistW] at hMul; linarith [hSubW, hMul]
  -- Final linear combination!
  have hC0W : 0 ≤ 2 * (p.c0 * Real.log (n : ℝ) / (n : ℝ)) * W0 :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg p.c0_pos.le hLogNN) hnPos.le)) hW0NN
  have hStaySigned :
      (if sgn then μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl, (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω -
          (-hExit * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st + promoSum)
        else -(μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl, (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω -
          (-hExit * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st + promoSum))) ≤
      (m : ℝ) * δ_B3_max * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st +
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0) * ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) +
      (((m : ℝ) ^ 2) * (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * vSc0) *
        ((m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + hExit + (m : ℝ) * (D : ℝ) * R1_max) := by
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact le_trans (neg_le_abs _) hStay
    · exact le_trans (le_abs_self _) hStay
  have hRefSigned :
      (if sgn then -(vRef1 - vRef0 - (-hExit + hCre + hPro) * vRef0)
        else (vRef1 - vRef0 - (-hExit + hCre + hPro) * vRef0)) ≤
      C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0 := by
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact le_trans (le_abs_self _) hRefEuler
    · exact le_trans (neg_le_abs _) hRefEuler
  have hDrift' : -(((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0) +
      (((m : ℝ) * conPsiEff * Real.log (n : ℝ) / (n : ℝ))
        - 2 * θLogDeriv / (n : ℝ)
        - (2 * conK2Post q - 2 * (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ)
        + 2 * ((r.template.placedSlots.card : ℝ) * conCstatePost q * p.uMax + (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ)) * W0 +
      (2 * (K_op : ℝ) * δ_B3_max) * vScEx0 + (conK2Post q / (n : ℝ)) * W0 ≤ 0 := by
    simpa [← hW0Eq] using hDrift
  set T_stay1 : ℝ := ((2 : ℝ) ^ (D * K_op) * C_con * ((K_op : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm_max : ℝ) ^ 3) * pairCap)) * vSc0
  set T_stay2 : ℝ := (((K_op : ℝ) ^ 2) * (500000 * C_w ^ p.Mstk) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) *
      ((K_op : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + (K_op : ℝ) * conPsiEff * (Real.log (n : ℝ) / (n : ℝ)) + (K_op : ℝ) * (D : ℝ) * R1_max)) * vSc0
  set T_cre : ℝ := (p.Mstk : ℝ) * ((1 + errPick) * (p.uMax / ((n : ℝ) * c_beta))) *
      ((K_op : ℝ) * ((D : ℝ) * R1_max + P_thin_max) * ((2 : ℝ) ^ (D * K_op) * C_con) + (K_op : ℝ) * C_selfGB * (1 / (RB2 : ℝ))) * vSc0
  set T_step : ℝ := C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * vSc0
  set T_ret : ℝ := (2 * (p_col_max + 1 / Q_min) * C_G) * vSc0
  set T_s1 : ℝ := 2 * ((r.freeState1Count : ℝ) * p.Cdir / (n : ℝ)) * W0
  set T_pl : ℝ := 2 * ((r.template.placedSlots.card : ℝ) * conCstatePost q * p.uMax / (n : ℝ)) * W0
  set T_errW : ℝ := 2 * (p.Mstk : ℝ) * (p.uMax / (n : ℝ)) * errPick * ((egloL n) ^ (3 * q.Mfac) / egloEClock p n j) * W0
  set T_c0fV : ℝ := ((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) * fV0 * vScEx0
  set T_b3Ex : ℝ := (2 * (K_op : ℝ) * δ_B3_max) * vScEx0
  set T_b3W : ℝ := (2 * (K_op : ℝ) * δ_B3_max) * W0
  set T_psiW : ℝ := ((m : ℝ) * conPsiEff * Real.log (n : ℝ) / (n : ℝ)) * W0
  set T_c0W : ℝ := 2 * (p.c0 * Real.log (n : ℝ) / (n : ℝ)) * W0
  set T_thW : ℝ := (2 * θLogDeriv / (n : ℝ)) * W0
  set T_k2W : ℝ := (conK2Post q / (n : ℝ)) * W0
  set T_stepW : ℝ := C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * W0
  have hRetShift' : μ.condExp ℱ j (fun ω' => liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ω ≤
      μ.condExp ℱ j (fun ω' => G (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - G j st) ω + T_ret :=
    le_trans hRetShift (le_of_eq (by dsimp only [T_ret]; ring))
  have hStayErrLe' :
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0) * ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) +
      (((m : ℝ) ^ 2) * (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * vSc0) *
        ((m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + hExit + (m : ℝ) * (D : ℝ) * R1_max) ≤
      T_stay1 + T_stay2 :=
    le_trans hStayErrLe (le_of_eq (add_mul _ _ _))
  have hAllRemW' : T_b3W + T_stay1 + T_stay2 + T_cre + 2 * T_step + T_ret + T_stepW + T_errW ≤ T_k2W := by
    have hDistVSc : ∀ a b c d e v : ℝ, (a + b + c + d + e) * v = a * v + b * v + c * v + d * v + e * v :=
      fun _ _ _ _ _ _ => by ring
    have h2Cstep : (2 * C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2)) * vSc0 = 2 * T_step := by dsimp only [T_step]; ring
    rw [hDistVSc, h2Cstep] at hAllRemW
    have hA : T_b3W + (T_stay1 + T_stay2 + T_cre + 2 * T_step + T_ret) + T_stepW + T_errW ≤ T_k2W := hAllRemW
    linarith [hA]
  have hBarStep0 : (((1 / 100 : ℝ) * p.c0) * (Real.log (n : ℝ) / (n : ℝ)) - hExit + hCre + hPro) * (fV0 * vScEx0) +
      (2 * (p.c0 * Real.log (n : ℝ) + θLogDeriv + conK2Post q - (r.freeState1Count : ℝ) * p.Cdir) / (n : ℝ) - 2 * hExit) * W0 -
      C_step * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) * (vSc0 + W0) ≤
      conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j := hBarStep
  have hBarStep' : T_c0fV - hExit * (fV0 * vScEx0) + hCre * (fV0 * vScEx0) + hPro * (fV0 * vScEx0) +
      T_c0W + T_thW + 2 * T_k2W - T_s1 - 2 * (hExit * W0) - T_step - T_stepW ≤
      conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j :=
    le_trans (le_of_eq (by dsimp only [T_c0fV, T_c0W, T_thW, T_k2W, T_s1, T_step, T_stepW]; ring)) hBarStep0
  have hDrift'' : -T_c0fV + T_psiW - T_thW - 2 * T_k2W + T_pl + 2 * T_s1 + T_b3Ex + T_k2W ≤ 0 :=
    le_trans (le_of_eq (by dsimp only [T_c0fV, T_psiW, T_thW, T_k2W, T_pl, T_s1, T_b3Ex]; ring)) hDrift'
  have hC0W' : 0 ≤ T_c0W := hC0W
  have hExitW' : hExit * W0 ≤ T_psiW := hExitW
  have hB3Bound' : (m : ℝ) * δ_B3_max * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st ≤ T_b3Ex + T_b3W := hB3Bound
  have hCreateErr' :
      (if sgn then μ.condExp ℱ j (fun ω' => ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
            (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω - createSum
        else -(μ.condExp ℱ j (fun ω' => ∑ f ∈ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r) \ F_pl,
            (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω) + createSum) ≤ T_cre := hCreateErr
  have hPromoBound' : (if sgn then promoSum - hPro * vRef0 else -promoSum + hPro * vRef0) ≤ hPro * (fV0 * vScEx0) + T_s1 := hPromoBound
  have hCreateBound' : (if sgn then createSum - hCre * vRef0 else -createSum + hCre * vRef0) ≤ hCre * (fV0 * vScEx0) + T_pl + T_errW := hCreateBound
  have hRefDist : (-hExit + hCre + hPro) * vRef0 = (-hExit) * vRef0 + hCre * vRef0 + hPro * vRef0 := by ring
  have hRefSigned' :
      (if sgn then -(vRef1 - vRef0 - ((-hExit) * vRef0 + hCre * vRef0 + hPro * vRef0))
        else (vRef1 - vRef0 - ((-hExit) * vRef0 + hCre * vRef0 + hPro * vRef0))) ≤ T_step := by
    rw [hRefDist] at hRefSigned; exact hRefSigned
  have hNegEx : -hExit * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st =
      (-hExit) * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st := by ring
  have hStaySigned' :
      (if sgn then μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl, (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω -
          ((-hExit) * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st + promoSum)
        else -(μ.condExp ℱ j (fun ω' => ∑ f ∈ F_pl, (indF f (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) - indF f st)) ω -
          ((-hExit) * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st + promoSum))) ≤
      (m : ℝ) * δ_B3_max * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st +
      ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0) * ((m : ℝ) * (H_sl_max * P_thin_max) + 2 * ((max 1 Dm : ℝ) ^ 3) * pairCap) +
      (((m : ℝ) ^ 2) * (500000 * C_w ^ M) * ((n : ℝ) ^ (-(37 / 100 : ℝ) * certEps0)) * vSc0) *
        ((m : ℝ) * ((D : ℝ) * R1_max + H_sl_max + P_thin_max) + hExit + (m : ℝ) * (D : ℝ) * R1_max) := by
    rw [hNegEx] at hStaySigned; exact hStaySigned
  have hExitNeg' :
      (if sgn then (-hExit) * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st - (-hExit) * vRef0
        else -((-hExit) * conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st) + (-hExit) * vRef0) ≤
      -(hExit * (fV0 * vScEx0)) - hExit * W0 := by
    refine le_trans (le_of_eq ?_) hExitNeg
    dsimp only [ΔV]; cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hRawBound :
      (if sgn then μ.condExp ℱ j (fun ω' => conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st) ω - (vRef1 - vRef0)
        else -(μ.condExp ℱ j (fun ω' => conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
            conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st) ω - (vRef1 - vRef0))) ≤
      -(hExit * (fV0 * vScEx0)) - hExit * W0 + hPro * (fV0 * vScEx0) + T_s1 +
      hCre * (fV0 * vScEx0) + T_pl + T_errW + T_b3Ex + T_b3W + T_stay1 + T_stay2 + T_cre + T_step := by
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hStaySigned' hCreateErr' hPromoBound' hCreateBound' hRefSigned' hExitNeg' ⊢
      linarith [hVSplit, hStaySigned', hStayErrLe', hB3Bound', hCreateErr', hPromoBound', hCreateBound', hRefSigned', hExitNeg']
    · simp only [↓reduceIte] at hStaySigned' hCreateErr' hPromoBound' hCreateBound' hRefSigned' hExitNeg' ⊢
      linarith [hVSplit, hStaySigned', hStayErrLe', hB3Bound', hCreateErr', hPromoBound', hCreateBound', hRefSigned', hExitNeg']
  linarith [hRetShift', hCondG, hRawBound, hBarStep', hExitW', hC0W', hAllRemW', hDrift'']

/-! ### 5. Weighted-Bernoulli Concentration, Observable Bad Steps, Jump Caps & Quadratic Variation -/

/-- Weighted independent Bernoulli Chernoff bound: for `0 ≤ w u ≤ M_w` (`0 < M_w`), `0 ≤ p u ≤ 1`, `0 ≤ t`,
    `P(∑ w_u ξ_u ≥ 2 E + M_w * t) ≤ exp(-t)`! -/
theorem weighted_bern_chernoff_le {α : Type*} [Fintype α] [DecidableEq α]
    (p w : α → ℝ) {M_w t : ℝ} (hMw : 0 < M_w) (ht : 0 ≤ t)
    (hp : ∀ u, 0 ≤ p u ∧ p u ≤ 1) (hw : ∀ u, 0 ≤ w u ∧ w u ≤ M_w) :
    let E : ℝ := ∑ u : α, w u * p u
    (∑ bits : α → Bool,
      if 2 * E + M_w * t ≤ ∑ u : α, (if bits u = true then w u else 0) then bernWeight p bits else 0) ≤
    Real.exp (-t) := by
  intro E
  set θ : ℝ := 1 / M_w
  have hθPos : 0 < θ := div_pos zero_lt_one hMw
  have hBernNN : ∀ bits : α → Bool, 0 ≤ bernWeight p bits := fun bits => by
    unfold bernWeight; refine Finset.prod_nonneg fun u _ => ?_
    split_ifs <;> linarith [(hp u).1, (hp u).2]
  -- MGF factorization: `∑ bits, bernWeight p bits * exp(θ * X bits) = ∏ u, ((1 - p u) + p u * exp(θ * w u))`!
  have hMGF : (∑ bits : α → Bool, bernWeight p bits * Real.exp (θ * ∑ u : α, if bits u = true then w u else 0)) ≤
      Real.exp (2 * θ * E) := by
    let g : α → Bool → ℝ := fun u b =>
      if b = true then p u * Real.exp (θ * w u) else (1 - p u)
    have hFactor : ∀ bits : α → Bool,
        bernWeight p bits * Real.exp (θ * ∑ u : α, if bits u = true then w u else 0) =
        ∏ u : α, g u (bits u) := fun bits => by
      unfold bernWeight
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      dsimp only [g]; split_ifs <;> simp [mul_zero, Real.exp_zero]
    simp_rw [hFactor, ← Fintype.prod_sum]
    have hEach : ∀ u : α, (∑ b : Bool, g u b) ≤ Real.exp (2 * θ * (w u * p u)) := fun u => by
      rw [Fintype.sum_bool]; dsimp only [g]; rw [if_pos rfl, if_neg Bool.false_ne_true]
      have hx0 : 0 ≤ θ * w u := mul_nonneg hθPos.le (hw u).1
      have hx1 : θ * w u ≤ 1 := by dsimp [θ]; rw [one_div_mul_eq_div, div_le_one hMw]; exact (hw u).2
      have hExpConv : Real.exp (θ * w u) ≤ 1 + 2 * (θ * w u) := by
        have hC := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hx1) hx0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hC
        have hE3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        nlinarith
      have hLin : (1 - p u) + p u * Real.exp (θ * w u) ≤ 1 + 2 * θ * (w u * p u) := by
        have h1 := mul_le_mul_of_nonneg_left hExpConv (hp u).1
        linarith
      linarith [hLin, Real.add_one_le_exp (2 * θ * (w u * p u))]
    calc ∏ u : α, (∑ b : Bool, g u b)
        ≤ ∏ u : α, Real.exp (2 * θ * (w u * p u)) :=
          Finset.prod_le_prod₀ (fun u _ => Finset.sum_nonneg fun b _ => by
            dsimp [g]; split_ifs
            · exact mul_nonneg (hp u).1 (Real.exp_pos _).le
            · linarith [(hp u).2]) (fun u _ => hEach u)
      _ = Real.exp (∑ u : α, 2 * θ * (w u * p u)) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * θ * E) := by rw [← Finset.mul_sum]
  -- Markov's inequality on `exp(θ * X) ≥ exp(2 * θ * E + t)`!
  have hMarkov : Real.exp (2 * θ * E + t) *
      (∑ bits : α → Bool,
        if 2 * E + M_w * t ≤ ∑ u : α, (if bits u = true then w u else 0) then bernWeight p bits else 0) ≤
      ∑ bits : α → Bool, bernWeight p bits * Real.exp (θ * ∑ u : α, if bits u = true then w u else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun bits _ => ?_
    split_ifs with hGe
    · have hArg : 2 * θ * E + t ≤ θ * ∑ u : α, if bits u = true then w u else 0 := by
        have h1 := mul_le_mul_of_nonneg_left hGe hθPos.le
        have hEq : θ * (2 * E + M_w * t) = 2 * θ * E + t := by dsimp [θ]; field_simp [hMw.ne'] <;> ring
        linarith
      have hExp := Real.exp_le_exp.mpr hArg
      have hMul := mul_le_mul_of_nonneg_left hExp (hBernNN bits)
      linarith
    · rw [mul_zero]; exact mul_nonneg (hBernNN bits) (Real.exp_pos _).le
  have hComb := le_trans hMarkov hMGF
  have hPos := Real.exp_pos (2 * θ * E + t)
  rw [← le_div_iff₀' hPos, ← Real.exp_sub] at hComb
  convert hComb using 2; ring

/-- Exact second-moment upper bound for weighted independent Bernoullis:
    `E[(∑ w_u ξ_u)^2] ≤ M_w * E + E^2`! -/
theorem weighted_bern_secondMoment_le {α : Type*} [Fintype α] [DecidableEq α]
    (p w : α → ℝ) {M_w : ℝ} (hp : ∀ u, 0 ≤ p u) (hw : ∀ u, 0 ≤ w u ∧ w u ≤ M_w) :
    let E : ℝ := ∑ u : α, w u * p u
    (∑ bits : α → Bool, bernWeight p bits * (∑ u : α, if bits u = true then w u else 0) ^ 2) ≤
      M_w * E + E ^ 2 := by
  intro E
  have hExpand : (∑ bits : α → Bool, bernWeight p bits * (∑ u : α, if bits u = true then w u else 0) ^ 2) =
      ∑ u : α, ∑ v : α, w u * w v *
        (∑ bits : α → Bool, if bits u = true ∧ bits v = true then bernWeight p bits else 0) := by
    have hSq : ∀ bits : α → Bool,
        bernWeight p bits * (∑ u : α, if bits u = true then w u else 0) ^ 2 =
        ∑ u : α, ∑ v : α, w u * w v * (if bits u = true ∧ bits v = true then bernWeight p bits else 0) := fun bits => by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : bits u = true <;> by_cases hv : bits v = true <;> simp [hu, hv] <;> ring
    simp_rw [hSq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
  rw [hExpand]
  have hEach : ∀ u v : α,
      w u * w v * (∑ bits : α → Bool, if bits u = true ∧ bits v = true then bernWeight p bits else 0) =
      if u = v then w u * w u * p u else (w u * p u) * (w v * p v) := fun u v => by
    by_cases huv : u = v
    · subst huv; rw [if_pos rfl]
      have hS : (∑ bits : α → Bool, if bits u = true ∧ bits u = true then bernWeight p bits else 0) = p u := by
        simpa [and_self] using bernWeight_marginal p u
      rw [hS]
    · rw [if_neg huv, bernWeight_pair_marginal p huv]; ring
  simp_rw [hEach]
  have hSplit : (∑ u : α, ∑ v : α, if u = v then w u * w u * p u else (w u * p u) * (w v * p v)) ≤
      (∑ u : α, w u * w u * p u) + (∑ u : α, ∑ v : α, (w u * p u) * (w v * p v)) := by
    have hPt : ∀ u v : α, (if u = v then w u * w u * p u else (w u * p u) * (w v * p v)) ≤
        (if u = v then w u * w u * p u else 0) + (w u * p u) * (w v * p v) := fun u v => by
      split_ifs <;> nlinarith [mul_nonneg (hw u).1 (hp u), mul_nonneg (hw v).1 (hp v)]
    calc _ ≤ ∑ u : α, ∑ v : α, ((if u = v then w u * w u * p u else 0) + (w u * p u) * (w v * p v)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hPt u v
      _ = (∑ u : α, ∑ v : α, if u = v then w u * w u * p u else 0) + ∑ u : α, ∑ v : α, (w u * p u) * (w v * p v) := by
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by congr 1; refine Finset.sum_congr rfl fun u _ => by simp
  have hDiag : (∑ u : α, w u * w u * p u) ≤ M_w * E := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (hw u).2 (mul_nonneg (hw u).1 (hp u))
    linarith
  have hOff : (∑ u : α, ∑ v : α, (w u * p u) * (w v * p v)) = E ^ 2 := by
    dsimp only [E]; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  linarith

set_option maxHeartbeats 4000000 in
/-- One-step deterministic `O(ln n / n) * vSc0` Lipschitz bound on `conResVRef` and `conResBarrierExact`,
    valid for EVERY `j < N` and EVERY `r` (even without `ρ_i > 0` or `k_act < j`)! -/
theorem conResVRef_and_barrier_oneStep_lip (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ}
    (hn8 : 8 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hLogSm : (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4)
    (hK1Sm : conK1Post q * (certScheduleBaseActual.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hK2Sm : (certScheduleBaseActual.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hm : 0 < m_micro) (hMLe : M ≤ certScheduleBaseActual.Mstk)
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_op : ℕ := 2 * p.Mstk + 1
    let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
    let C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) *
      (p.uMax + 1 + C_deltaQ)
    let C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
      ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
      ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
      (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
    let C_det : ℝ := (2 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W
    |conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVRef hn M_dir RB2 R_bdy hm D₀ r j| +
    |conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j| ≤
      C_det * (Real.log (n : ℝ) / (n : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
  intro p hn D K_op C_deltaQ C_lip_ref C_lip_W C_det
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogPos : 0 < Real.log (n : ℝ) := by linarith
  have hInvN : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hLogGe1 hnPos.le
  -- Per-factor 1-step Lipschitz bounds (`O(1 / n)` for `ρ, β₁, β₀`, `O(ln n / n)` for `qSl`):
  have hRhoLip : ∀ c : PaperRefinedCell p.R0,
      0 ≤ concreteRhoCell n j c ∧ concreteRhoCell n j c ≤ 320000 ∧
      0 ≤ concreteRhoCell n (j + 1) c ∧ concreteRhoCell n (j + 1) c ≤ 320000 ∧
      |concreteRhoCell n (j + 1) c - concreteRhoCell n j c| ≤ p.uMax / (n : ℝ) := fun c => by
    refine ⟨concreteRhoCell_nonneg j c, unifiedStepCellDensity_le hn hj.le c,
            concreteRhoCell_nonneg (j + 1) c, unifiedStepCellDensity_le hn (Nat.succ_le_of_lt hj) c, ?_⟩
    have hDiff : concreteRhoCell n (j + 1) c - concreteRhoCell n j c =
        unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c / (n : ℝ) := by
      unfold concreteRhoCell unifiedStepCellDensityGen; rw [Finset.sum_range_succ]; ring
    rw [hDiff, abs_of_nonneg (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) hnPos.le)]
    have huLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c ≤ p.uMax := by
      have h1 := stage_cell_velocity_le (certStageOfStep n j) c; have hU : p.uMax = 165000 := certScheduleBaseActual_uMax; linarith [h1, hU]
    exact div_le_div_of_nonneg_right huLe hnPos.le
  have hBetaLip : ∀ (c : PaperRefinedCell p.R0) (d : PaperBand1DirIdx p.R0),
      0 ≤ concreteBeta1Cell M_dir n j c d ∧ concreteBeta1Cell M_dir n j c d ≤ 1 ∧
      0 ≤ concreteBeta1Cell M_dir n (j + 1) c d ∧ concreteBeta1Cell M_dir n (j + 1) c d ≤ 1 ∧
      |concreteBeta1Cell M_dir n (j + 1) c d - concreteBeta1Cell M_dir n j c d| ≤ (p.uMax + 1) / (n : ℝ) ∧
      0 ≤ band1Beta0Step M_dir n j d.1 (c.band1Band d) ∧ band1Beta0Step M_dir n j d.1 (c.band1Band d) ≤ 1 ∧
      0 ≤ band1Beta0Step M_dir n (j + 1) d.1 (c.band1Band d) ∧ band1Beta0Step M_dir n (j + 1) d.1 (c.band1Band d) ≤ 1 ∧
      |band1Beta0Step M_dir n (j + 1) d.1 (c.band1Band d) - band1Beta0Step M_dir n j d.1 (c.band1Band d)| ≤ (p.uMax + 1) / (n : ℝ) := fun c d => by
    have hB1Le1 : ∀ t, 0 ≤ concreteBeta1Cell M_dir n t c d ∧ concreteBeta1Cell M_dir n t c d ≤ 1 := fun t => by
      unfold concreteBeta1Cell band1Beta1StepGen beta1Of
      refine ⟨mul_nonneg (band1ParamOfLoad_nonneg _) (Real.exp_pos _).le, ?_⟩
      generalize band1ParamOfLoad _ = Λ
      have h1 : 1 + Λ ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
      have hM := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-Λ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hM; nlinarith [Real.exp_pos (-Λ)]
    have hB0Le1 : ∀ t, 0 ≤ band1Beta0Step M_dir n t d.1 (c.band1Band d) ∧ band1Beta0Step M_dir n t d.1 (c.band1Band d) ≤ 1 := fun t =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (band1ParamOfLoad_nonneg _))⟩
    set Λ0 := band1CumLoadStep M_dir n j d.1 (c.band1Band d)
    set Λ1 := band1CumLoadStep M_dir n (j + 1) d.1 (c.band1Band d)
    have hΛDiff : 0 ≤ Λ1 - Λ0 ∧ Λ1 - Λ0 ≤ (p.uMax + 1) / (n : ℝ) := by
      have hEq : Λ1 - Λ0 = band1TildeLambda M_dir (certStageOfStep n j) d.1 (c.band1Band d) / (n : ℝ) := by
        dsimp only [Λ0, Λ1]; unfold band1CumLoadStep band1CumLoadStepGen band1TildeLambda; rw [Finset.sum_range_succ, mul_add]; ring
      rw [hEq]; refine ⟨div_nonneg (band1TildeLambdaGen_pos _ _ _ _ _ _).le hnPos.le, div_le_div_of_nonneg_right ?_ hnPos.le⟩
      exact (band1TildeLambda_le_uMax_add_one M_dir (certStageOfStep n j) d.1 (c.band1Band d)).2
    have hΛ00 : 0 ≤ Λ0 := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
    have hΛ1Cap : Λ1 ≤ 2 - 0.45 * certEpsDir := by
      have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k
        (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d (c.band1Band d)
      have hMono : Λ1 ≤ band1CumLoadStep M_dir n (Nat.floor (certMass * (n : ℝ))) d.1 (c.band1Band d) := by
        dsimp only [Λ1]; unfold band1CumLoadStep band1CumLoadStepGen
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hj))
          fun s _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
      have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
      rw [h45] at hEnd; exact le_trans hMono hEnd
    have hEpsD : (0 : ℝ) < certEpsDir := by unfold certEpsDir; norm_num
    have hΛ0Le1 : Λ0 ≤ Λ1 := by linarith [hΛDiff.1]
    have hSpec0 := band1ParamOfLoad_spec (Λ := Λ0) hΛ00 (by linarith)
    have hSpec1 := band1ParamOfLoad_spec (Λ := Λ1) (by linarith) (by linarith)
    have hu0Le1 : band1ParamOfLoad Λ0 ≤ band1ParamOfLoad Λ1 := band1ParamOfLoad_mono hΛ00 hΛ0Le1 (by linarith)
    set u0 := band1ParamOfLoad Λ0; set u1 := band1ParamOfLoad Λ1
    have hCapDiff : (2 + u0) * Real.exp (-u0) - (2 + u1) * Real.exp (-u1) = Λ1 - Λ0 := by
      have h0 := hSpec0.2; have h1 := hSpec1.2; unfold band1Cap at h0 h1; linarith
    have hB0Diff : 0 ≤ Real.exp (-u0) - Real.exp (-u1) ∧ Real.exp (-u0) - Real.exp (-u1) ≤ Λ1 - Λ0 := by
      refine ⟨by linarith [Real.exp_le_exp.mpr (show -u1 ≤ -u0 by linarith)], ?_⟩
      have hDec : (1 + u1) * Real.exp (-u1) ≤ (1 + u0) * Real.exp (-u0) := by
        have h1 : 1 + (u1 - u0) ≤ Real.exp (u1 - u0) := by linarith [Real.add_one_le_exp (u1 - u0)]
        have h2 : (1 + u1) ≤ (1 + u0) * Real.exp (u1 - u0) := by nlinarith [hSpec0.1, Real.exp_pos (u1 - u0)]
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u1)).le
        rw [mul_assoc, ← Real.exp_add] at h3
        have hE : (u1 - u0) + (-u1) = -u0 := by ring
        rw [hE] at h3; exact h3
      linarith
    have hB1Diff : |u1 * Real.exp (-u1) - u0 * Real.exp (-u0)| ≤ Λ1 - Λ0 := by
      have hId : u1 * Real.exp (-u1) - u0 * Real.exp (-u0) = 2 * (Real.exp (-u0) - Real.exp (-u1)) - (Λ1 - Λ0) := by linarith
      rw [hId]; exact abs_le.mpr ⟨by linarith [hB0Diff.1], by linarith [hB0Diff.2]⟩
    refine ⟨(hB1Le1 j).1, (hB1Le1 j).2, (hB1Le1 (j + 1)).1, (hB1Le1 (j + 1)).2, le_trans hB1Diff hΛDiff.2,
            (hB0Le1 j).1, (hB0Le1 j).2, (hB0Le1 (j + 1)).1, (hB0Le1 (j + 1)).2,
            by rw [abs_sub_comm]; change |Real.exp (-u0) - Real.exp (-u1)| ≤ _; rw [abs_of_nonneg hB0Diff.1]; exact le_trans hB0Diff.2 hΛDiff.2⟩
  have hQSlLip : ∀ c : PaperRefinedCell p.R0,
      let qRat := concreteQSlCell hn M_dir RB2 (j + 1) c / concreteQSlCell hn M_dir RB2 j c
      0 ≤ qRat ∧ qRat ≤ 1 ∧ |qRat - 1| ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := fun c => by
    intro qRat
    have hPos : 0 < qRat := div_pos (Real.exp_pos _) (Real.exp_pos _)
    set g : ℝ → ℝ := fun x => concreteAlphaDiscDerivBarStepGen (gridTreeGet certStageGrid)
      (gridTreeGet certValGrid) certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c x
    set Δα : ℝ := ((∫ x in (0 : ℝ)..(1 / (n : ℝ)), g x) + 20 * p.C0 * p.uMax * p.eta1 / (n : ℝ)) * Real.log (n : ℝ)
    have hRatEq : qRat = Real.exp (-Δα) := by
      dsimp only [qRat, Δα, g]; unfold concreteQSlCell concreteQSlHatGen concreteAlphaTotGen
      rw [← Real.exp_sub]; congr 1; rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; ring
    have hΔ0 : 0 ≤ Δα := mul_nonneg (add_nonneg (intervalIntegral.integral_nonneg (by positivity) fun x hx =>
      concreteAlphaDiscDerivBarStepGen_nonneg _ _ _ _ hn _ _ _ j c hx.1)
      (by have := p.C0_pos; have := p.huMax_ge1; have := p.eta1_pos; positivity)) hLogPos.le
    have hLe1 : qRat ≤ 1 := by rw [hRatEq]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hQuad := left_integral_error (g := g) (h := 1 / (n : ℝ)) (L := certAlphaDiscStepLip) (by positivity)
      ((concreteAlphaDiscDerivBarStepGen_continuous hn p.R0 M_dir RB2 j c).continuousOn)
      (fun x hx => concreteAlphaDiscDerivBarStepGen_bounds (by omega) p.R0 M_dir RB2 j c hx.1)
    have hg0 : g 0 = concreteAlphaDiscDerivBarGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid)
        certStageMass (certStageOfStep n) hn p.R0 M_dir RB2 j c := concreteAlphaDiscDerivBarStepGen_zero _ _ _ _ hn p.R0 M_dir RB2 j c
    have hαLe := concreteAlphaDiscDerivBarGen_le_const (by omega) p.R0 M_dir RB2 hj.le c
    have hΔHi : Δα ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hI := hQuad.2; rw [hg0] at hI
      have hLip1 : certAlphaDiscStepLip * (1 / (n : ℝ)) ^ 2 / 2 ≤ certAlphaDiscStepLip * (1 / (n : ℝ)) := by
        have h1 : (1 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by rw [sq]; nlinarith [div_nonneg zero_le_one hnPos.le, show (1 / (n : ℝ)) ≤ 1 by rw [div_le_one hnPos]; exact_mod_cast (by omega : 1 ≤ n)]
        unfold certAlphaDiscStepLip; nlinarith
      have hSum : (∫ x in (0 : ℝ)..(1 / (n : ℝ)), g x) + 20 * p.C0 * p.uMax * p.eta1 / (n : ℝ) ≤ C_deltaQ / (n : ℝ) := by
        have hPsi : 20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax ≤ conPsiEff := by
          unfold conPsiEff; have := p.Cdir_pos; linarith [show 0 ≤ (D : ℝ) * p.Cdir by positivity]
        dsimp only [C_deltaQ]
        have h1 : (1 / (n : ℝ)) * g 0 ≤ certAlphaDiscDerivMax / (n : ℝ) := by rw [hg0, one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hαLe hnPos.le
        have h2 : certAlphaDiscStepLip * (1 / (n : ℝ)) = certAlphaDiscStepLip / (n : ℝ) := by ring
        have h3 : (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) / (n : ℝ) ≤ C_deltaQ / (n : ℝ) :=
          div_le_div_of_nonneg_right (by dsimp [C_deltaQ]; linarith) hnPos.le
        have hAdd : (20 * p.C0 * p.uMax * p.eta1 + certAlphaDiscDerivMax + certAlphaDiscStepLip) / (n : ℝ) =
            20 * p.C0 * p.uMax * p.eta1 / (n : ℝ) + certAlphaDiscDerivMax / (n : ℝ) + certAlphaDiscStepLip / (n : ℝ) := by ring
        linarith
      calc Δα ≤ (C_deltaQ / (n : ℝ)) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hSum hLogPos.le
        _ = C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    refine ⟨hPos.le, hLe1, ?_⟩
    rw [abs_of_nonpos (by linarith), neg_sub, hRatEq]
    linarith [Real.add_one_le_exp (-Δα)]
  -- Factor `vRef` and `vScEx` relative to `conResVScale r j` via a finite sum type `ι_ref`!
  let ι_ref := {i // i ∈ r.template.placedSlots} ⊕ ({i // i ∈ r.freeOpenSlots} × PaperBand1DirIdx p.R0) ⊕ {i // i ∈ r.freeOpenSlots}
  let xRef : ι_ref → ℝ := fun e => match e with
    | Sum.inl ⟨i, _⟩ => concreteRhoCell n j (band3RegionResCell (r.template.region i))
    | Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩) => if r.template.sig i d = true then concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d
        else band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)
    | Sum.inr (Sum.inr _) => 1
  let yRef : ι_ref → ℝ := fun e => match e with
    | Sum.inl ⟨i, _⟩ => concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))
    | Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩) => if r.template.sig i d = true then concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d
        else band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d)
    | Sum.inr (Sum.inr ⟨i, _⟩) => concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
        concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
  have hRefCard : Fintype.card ι_ref ≤ p.Mstk + K_op * D + K_op := by
    have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
    have hPlC : r.template.placedSlots.card ≤ p.Mstk := le_trans r.template.placedSlots_card_le hPL
    have hOpC : r.freeOpenSlots.card ≤ K_op := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; dsimp [K_op]; omega)
    dsimp only [ι_ref]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe]
    have hDCard : (paperBand1DirFinset p.R0).card = D := (Fintype.card_coe _).symm
    have hMul : r.freeOpenSlots.card * D ≤ K_op * D := Nat.mul_le_mul_right D hOpC
    rw [hDCard]; omega
  have hRefProdLip : |(∏ e : ι_ref, yRef e) - (∏ e : ι_ref, xRef e)| ≤ C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hL := finset_prod_lip (ι := ι_ref) Finset.univ xRef yRef (B := 320001) (δ := (p.uMax + 1 + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)))
      (by norm_num) (by have := p.huMax_ge1; have := conPsiEff_ge_two; unfold C_deltaQ certAlphaDiscStepLip; positivity)
      (fun e _ => by
        rcases e with ⟨i, _⟩ | (⟨⟨i, _⟩, d⟩ | ⟨i, _⟩)
        · have h := hRhoLip (band3RegionResCell (r.template.region i)); rw [abs_of_nonneg h.1]; linarith [h.2.1]
        · have h := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [xRef]; split_ifs
          · rw [abs_of_nonneg h.1]; linarith [h.2.1]
          · rw [abs_of_nonneg h.2.2.2.2.2.1]; linarith [h.2.2.2.2.2.2.1]
        · simp [xRef])
      (fun e _ => by
        rcases e with ⟨i, _⟩ | (⟨⟨i, _⟩, d⟩ | ⟨i, _⟩)
        · have h := hRhoLip (band3RegionResCell (r.template.region i)); rw [abs_of_nonneg h.2.2.1]; linarith [h.2.2.2.1]
        · have h := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [yRef]; split_ifs
          · rw [abs_of_nonneg h.2.2.1]; linarith [h.2.2.2.1]
          · rw [abs_of_nonneg h.2.2.2.2.2.2.2.1]; linarith [h.2.2.2.2.2.2.2.2.1]
        · have h := hQSlLip (band3RegionResCell (r.template.region i)); dsimp [yRef]; rw [abs_of_nonneg h.1]; linarith [h.2.1])
      (fun e _ => by
        rcases e with ⟨i, _⟩ | (⟨⟨i, _⟩, d⟩ | ⟨i, _⟩)
        · have h := (hRhoLip (band3RegionResCell (r.template.region i))).2.2.2.2
          have hS : p.uMax / (n : ℝ) ≤ p.uMax * (Real.log (n : ℝ) / (n : ℝ)) := by
            calc p.uMax / (n : ℝ) = p.uMax * (1 / (n : ℝ)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by have := p.huMax_ge1; linarith)
          have hC : 0 ≤ (1 + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) := by unfold C_deltaQ certAlphaDiscStepLip; have := conPsiEff_ge_two; positivity
          dsimp [xRef, yRef]; linarith
        · have h := hBetaLip (band3RegionResCell (r.template.region i)) d; dsimp [xRef, yRef]
          have hS : (p.uMax + 1) / (n : ℝ) ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
            calc (p.uMax + 1) / (n : ℝ) = (p.uMax + 1) * (1 / (n : ℝ)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by have := p.huMax_ge1; linarith)
          have hC : 0 ≤ C_deltaQ * (Real.log (n : ℝ) / (n : ℝ)) := by unfold C_deltaQ certAlphaDiscStepLip; have := conPsiEff_ge_two; positivity
          split_ifs
          · linarith [h.2.2.2.2.1]
          · linarith [h.2.2.2.2.2.2.2.2.2]
        · have h := (hQSlLip (band3RegionResCell (r.template.region i))).2.2; dsimp [xRef, yRef]
          have hC : 0 ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by have := p.huMax_ge1; positivity
          linarith)
    rw [Finset.card_univ] at hL
    have h1 : (Fintype.card ι_ref : ℝ) ≤ ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) := by exact_mod_cast hRefCard
    have h2 : (320001 : ℝ) ^ Fintype.card ι_ref ≤ (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) := pow_le_pow_right₀ (by norm_num) hRefCard
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (p.uMax + 1 + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) by have := p.huMax_ge1; have := conPsiEff_ge_two; unfold C_deltaQ certAlphaDiscStepLip; positivity)
    dsimp only [C_lip_ref]; linarith
  -- Connect `∏ xRef` and `∏ yRef` to `conResVRef` and `conResVScaleExact`!
  have hRefEq : ∀ (B_geo : ℝ),
      B_geo * (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) * (∏ e : ι_ref, xRef e) =
        B_geo * (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
          (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) ∧
      B_geo * (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) * (∏ e : ι_ref, yRef e) =
        B_geo * (∏ i ∈ r.template.placedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)) / (n : ℝ)) *
          (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) *
            concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i))) := fun B_geo => by
    have hX : ∏ e : ι_ref, xRef e =
        (∏ i ∈ r.template.placedSlots, concreteRhoCell n j (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i)) := by
      dsimp only [ι_ref]; rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
      simp only [xRef, Finset.prod_const_one, mul_one]
      rw [Finset.prod_coe_sort r.template.placedSlots (fun i => concreteRhoCell n j (band3RegionResCell (r.template.region i))),
          Finset.prod_coe_sort r.freeOpenSlots (fun i => ∏ d : PaperBand1DirIdx p.R0,
            if r.template.sig i d = true then concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d
            else band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))]
      have hMid : (∏ i ∈ r.freeOpenSlots, ∏ d : PaperBand1DirIdx p.R0,
            if r.template.sig i d = true then concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d
            else band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) =
          ∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n j (band3RegionResCell (r.template.region i)) (r.template.sig i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold band1SigProbStep band1SigProbStepGen
        refine Finset.prod_congr rfl fun d _ => ?_
        cases h : r.template.sig i d <;> rfl
      rw [hMid]
    have hY : ∏ e : ι_ref, yRef e =
        (∏ i ∈ r.template.placedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) := by
      dsimp only [ι_ref]; rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
      simp only [yRef]
      rw [Finset.prod_coe_sort r.template.placedSlots (fun i => concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i))),
          Finset.prod_coe_sort r.freeOpenSlots (fun i => ∏ d : PaperBand1DirIdx p.R0,
            if r.template.sig i d = true then concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d
            else band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d)),
          Finset.prod_coe_sort r.freeOpenSlots (fun i => concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)))]
      have hMid : (∏ i ∈ r.freeOpenSlots, ∏ d : PaperBand1DirIdx p.R0,
            if r.template.sig i d = true then concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d
            else band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d)) =
          ∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold band1SigProbStep band1SigProbStepGen
        refine Finset.prod_congr rfl fun d _ => ?_
        cases h : r.template.sig i d <;> rfl
      rw [hMid]; ring
    have hPl : ∀ t, (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
          (∏ i ∈ r.template.placedSlots, concreteRhoCell n t (band3RegionResCell (r.template.region i))) =
        ∏ i ∈ r.template.placedSlots, concreteRhoCell n t (band3RegionResCell (r.template.region i)) / (n : ℝ) := fun t => by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun _ _ => by ring
    have hQCancel : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => mul_div_cancel₀ _ (Real.exp_pos _).ne'
    constructor
    · rw [hX, Finset.prod_mul_distrib, ← hPl j]; ring
    · rw [hY, Finset.prod_mul_distrib, ← hPl (j + 1)]
      calc _ = B_geo * ((∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) * (∏ i ∈ r.template.placedSlots, concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)))) *
            ((∏ i ∈ r.freeOpenSlots, band1SigProbStep M_dir n (j + 1) (band3RegionResCell (r.template.region i)) (r.template.sig i)) *
            ((∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) *
             (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) / concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))))) := by ring
        _ = _ := by rw [hQCancel]
  have hVRefDiff : |conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVRef hn M_dir RB2 R_bdy hm D₀ r j| ≤
      C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
    have hE := hRefEq ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ)
    unfold conResVRef; rw [← hE.1, ← hE.2, ← mul_sub, abs_mul]
    have hBaseLe : 0 ≤ ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
        (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) ∧
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) *
        (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) ≤
        conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
      refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le), ?_⟩
      unfold conResVScale
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [conResGeoFloor_pos (by omega : 3 ≤ n) r])
        (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    rw [abs_of_nonneg hBaseLe.1]
    calc _ ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r j * (C_lip_ref * (Real.log (n : ℝ) / (n : ℝ))) :=
          mul_le_mul hBaseLe.2 hRefProdLip (abs_nonneg _) (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j).le
      _ = _ := by ring
  have hVScExDiff : |conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j| ≤
      C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
    have hE := hRefEq (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r)
    rw [conResVScaleExact_eq_prod, conResVScaleExact_eq_prod, ← hE.1, ← hE.2, ← mul_sub, abs_mul]
    have hVS : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r ≥ 0 := by linarith [conResGeoFloor_pos (by omega : 3 ≤ n) r, Nat.cast_nonneg (α := ℝ) (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card]
    have hEqV : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).card : ℝ) + conResGeoFloor r) *
        (∏ i ∈ r.template.placedSlots, (1 : ℝ) / (n : ℝ)) *
        (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
        conResVScale hn M_dir RB2 R_bdy hm D₀ r j := rfl
    rw [hEqV, abs_of_pos (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j)]
    calc _ ≤ conResVScale hn M_dir RB2 R_bdy hm D₀ r j * (C_lip_ref * (Real.log (n : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hRefProdLip (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j).le
      _ = _ := by ring
  -- `fV * vScEx` difference: `|fV(j+1) - fV(j)| ≤ 2 * p.c0 * (ln n / n)` and `vScEx ≤ C_lip_ref * vSc0`!
  have hFVDiff : |conResFV n (j + 1) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) -
      conResFV n j * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j| ≤
      (1 + 2 * p.c0) * C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
    have hId : conResFV n (j + 1) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) -
        conResFV n j * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j =
        (conResFV n (j + 1) - conResFV n j) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) +
        conResFV n j * (conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j) := by ring
    rw [hId]
    have hFV0Le1 : 0 ≤ conResFV n j ∧ conResFV n j ≤ 1 :=
      ⟨Real.rpow_nonneg (egloEClock_pos p n j).le _, Real.rpow_le_one (egloEClock_pos p n j).le (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.2 (by norm_num)⟩
    have hFVStep : |conResFV n (j + 1) - conResFV n j| ≤ 2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hRat : conResFV n (j + 1) = Real.exp ((1 / 100 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * conResFV n j := by
        unfold conResFV egloEClock eClock egloPsiStep
        rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [hRat, show Real.exp ((1 / 100 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * conResFV n j - conResFV n j =
          (Real.exp ((1 / 100 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) - 1) * conResFV n j by ring, abs_mul, abs_of_nonneg hFV0Le1.1]
      have hArg0 : 0 ≤ (1 / 100 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by have := p.c0_pos; positivity
      have hArg1 : (1 / 100 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
        have := conK2Post_pos q; have := p.c0_pos; nlinarith [hK2Sm]
      have hExpC : Real.exp ((1 / 100 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) - 1 ≤ 2 * ((1 / 100 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
        have hC := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hArg1) hArg0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hC
        have hE3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        nlinarith
      rw [abs_of_nonneg (by linarith [Real.add_one_le_exp ((1 / 100 : ℝ) * p.c0 * (Real.log (n : ℝ) / (n : ℝ)))])]
      calc _ ≤ (2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * 1 := mul_le_mul (by linarith) hFV0Le1.2 hFV0Le1.1 (by have := p.c0_pos; positivity)
        _ = _ := mul_one _
    have hVSc1Le : |conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1)| ≤ C_lip_ref * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
      have hB1 := (conResBarrierExact_le_const_vScale (RB2 := RB2) (R_bdy := R_bdy) q hQD (by omega) hm hMLe r (Nat.succ_le_of_lt hj)).1
      have hNN := le_trans (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r (j + 1)).1 (conResVRef_le_vScaleExact (by omega) M_dir RB2 R_bdy hm D₀ r (j + 1)).2
      rw [abs_of_nonneg hNN]
      have hAnti := conResVScale_anti (RB2 := RB2) (R_bdy := R_bdy) (by omega) hm r (Nat.le_succ j)
      have hCexLe : (320000 : ℝ) ^ p.Mstk ≤ C_lip_ref := by
        dsimp only [C_lip_ref]
        have h1 : (1 : ℝ) ≤ ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) := by exact_mod_cast (by dsimp [K_op]; omega : 1 ≤ p.Mstk + K_op * D + K_op)
        have h2 : (320000 : ℝ) ^ p.Mstk ≤ (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) :=
          le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (by omega))
        have h3 : (1 : ℝ) ≤ p.uMax + 1 + C_deltaQ := by unfold C_deltaQ certAlphaDiscStepLip; have := p.huMax_ge1; have := conPsiEff_ge_two; linarith
        have hP0 : (0 : ℝ) ≤ (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) := by positivity
        have h12 : (320000 : ℝ) ^ p.Mstk ≤ ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) :=
          le_trans h2 (le_mul_of_one_le_left hP0 h1)
        exact le_trans h12 (le_mul_of_one_le_right (le_trans (by positivity) h12) h3)
      exact le_trans (le_trans hB1 (mul_le_mul_of_nonneg_left hAnti (by positivity))) (mul_le_mul_of_nonneg_right hCexLe (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j).le)
    have hT1 : |(conResFV n (j + 1) - conResFV n j) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1)| ≤
        (2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * (C_lip_ref * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) := by
      rw [abs_mul]; exact mul_le_mul hFVStep hVSc1Le (abs_nonneg _) (by have := p.c0_pos; positivity)
    have hT2 : |conResFV n j * (conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j)| ≤
        1 * (C_lip_ref * (Real.log (n : ℝ) / (n : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) := by
      rw [abs_mul, abs_of_nonneg hFV0Le1.1]; exact mul_le_mul hFV0Le1.2 hVScExDiff (abs_nonneg _) zero_le_one
    linarith [abs_add_le ((conResFV n (j + 1) - conResFV n j) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1))
      (conResFV n j * (conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j))]
  -- `W_crit` difference via the same `hProdLip` on the factors of `W_crit`!
  have hWDiff : |conResWCrit q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j| ≤
      C_lip_W * (Real.log (n : ℝ) / (n : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
    let ampMul : ℝ → ℝ := fun x => localAmp (conK1Post q) (Real.log (n : ℝ)) x * (x + 1)
    have hAmpLip : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 320000 → 0 ≤ y → y ≤ 320000 →
        |y - x| ≤ (p.uMax + 1) / (n : ℝ) →
        |ampMul x| ≤ 320002 * Real.exp (conK1Post q) ∧ |ampMul y| ≤ 320002 * Real.exp (conK1Post q) ∧
        |ampMul y - ampMul x| ≤ (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) * (Real.log (n : ℝ) / (n : ℝ)) := by
      intro x y hx0 hxHi hy0 hyHi hxy
      have hAx := localAmp_bounds (conK1Post_pos q).le hLogPos hx0
      have hAy := localAmp_bounds (conK1Post_pos q).le hLogPos hy0
      have hB1 : |ampMul x| ≤ 320002 * Real.exp (conK1Post q) := by
        dsimp [ampMul]; rw [abs_of_nonneg (mul_nonneg (by linarith [hAx.1]) (by linarith))]; nlinarith [Real.exp_pos (conK1Post q)]
      have hB2 : |ampMul y| ≤ 320002 * Real.exp (conK1Post q) := by
        dsimp [ampMul]; rw [abs_of_nonneg (mul_nonneg (by linarith [hAy.1]) (by linarith))]; nlinarith [Real.exp_pos (conK1Post q)]
      have hADiff : |localAmp (conK1Post q) (Real.log (n : ℝ)) y - localAmp (conK1Post q) (Real.log (n : ℝ)) x| ≤
          2 * conK1Post q * (p.uMax + 1) * Real.exp (conK1Post q) * (Real.log (n : ℝ) / (n : ℝ)) := by
        set a := conK1Post q * Real.log (n : ℝ) * min x (1 / Real.log (n : ℝ))
        set b := conK1Post q * Real.log (n : ℝ) * min y (1 / Real.log (n : ℝ))
        have hMinLip : |min y (1 / Real.log (n : ℝ)) - min x (1 / Real.log (n : ℝ))| ≤ |y - x| := by
          have h1 : -(y - x) ≤ |y - x| := neg_le_abs _
          have h2 : y - x ≤ |y - x| := le_abs_self _
          rw [abs_le]; constructor
          · rcases le_total y (1 / Real.log (n : ℝ)) with hy | hy <;> rcases le_total x (1 / Real.log (n : ℝ)) with hx | hx
            · rw [min_eq_left hy, min_eq_left hx]; linarith
            · rw [min_eq_left hy, min_eq_right hx]; linarith
            · rw [min_eq_right hy, min_eq_left hx]; linarith
            · rw [min_eq_right hy, min_eq_right hx]; linarith [abs_nonneg (y - x)]
          · rcases le_total y (1 / Real.log (n : ℝ)) with hy | hy <;> rcases le_total x (1 / Real.log (n : ℝ)) with hx | hx
            · rw [min_eq_left hy, min_eq_left hx]; linarith
            · rw [min_eq_left hy, min_eq_right hx]; linarith
            · rw [min_eq_right hy, min_eq_left hx]; linarith
            · rw [min_eq_right hy, min_eq_right hx]; linarith [abs_nonneg (y - x)]
        have hba : |b - a| ≤ conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
          have hEq : b - a = conK1Post q * Real.log (n : ℝ) * (min y (1 / Real.log (n : ℝ)) - min x (1 / Real.log (n : ℝ))) := by dsimp [a, b]; ring
          rw [hEq, abs_mul, abs_of_nonneg (mul_nonneg (conK1Post_pos q).le hLogPos.le)]
          calc conK1Post q * Real.log (n : ℝ) * |min y (1 / Real.log (n : ℝ)) - min x (1 / Real.log (n : ℝ))|
              ≤ conK1Post q * Real.log (n : ℝ) * ((p.uMax + 1) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (le_trans hMinLip hxy) (mul_nonneg (conK1Post_pos q).le hLogPos.le)
            _ = _ := by ring
        have hba1 : |b - a| ≤ 1 := le_trans hba hK1Sm
        have haLe : a ≤ conK1Post q := by
          dsimp [a]; have hM : min x (1 / Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := min_le_right _ _
          have h1 := mul_le_mul_of_nonneg_left hM (mul_nonneg (conK1Post_pos q).le hLogPos.le)
          have hE : conK1Post q * Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) = conK1Post q := by field_simp [hLogPos.ne']
          linarith
        have hbLe : b ≤ conK1Post q := by
          dsimp [b]; have hM : min y (1 / Real.log (n : ℝ)) ≤ 1 / Real.log (n : ℝ) := min_le_right _ _
          have h1 := mul_le_mul_of_nonneg_left hM (mul_nonneg (conK1Post_pos q).le hLogPos.le)
          have hE : conK1Post q * Real.log (n : ℝ) * (1 / Real.log (n : ℝ)) = conK1Post q := by field_simp [hLogPos.ne']
          linarith
        have hExpDiff : ∀ {u v : ℝ}, u ≤ v → v ≤ conK1Post q → v - u ≤ 1 →
            Real.exp v - Real.exp u ≤ 2 * Real.exp (conK1Post q) * (v - u) := by
          intro u v huv hv hvu1
          have hEq : Real.exp v - Real.exp u = Real.exp u * (Real.exp (v - u) - 1) := by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
          rw [hEq]
          have hC := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hvu1) (sub_nonneg.mpr huv) (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hC
          have hE3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          have hEu : Real.exp u ≤ Real.exp (conK1Post q) := Real.exp_le_exp.mpr (le_trans huv hv)
          have hC1 : Real.exp (v - u) - 1 ≤ 2 * (v - u) := by nlinarith
          have hStep1 : Real.exp u * (Real.exp (v - u) - 1) ≤ Real.exp u * (2 * (v - u)) :=
            mul_le_mul_of_nonneg_left hC1 (Real.exp_pos u).le
          have hStep2 : Real.exp u * (2 * (v - u)) ≤ Real.exp (conK1Post q) * (2 * (v - u)) :=
            mul_le_mul_of_nonneg_right hEu (by linarith)
          linarith
        change |Real.exp b - Real.exp a| ≤ _
        rcases le_total a b with hab | hba'
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab))]
          have h1 := hExpDiff hab hbLe (by rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hba1; exact hba1)
          have h2 : b - a ≤ conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hba
          nlinarith [Real.exp_pos (conK1Post q)]
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba'))]
          have h1 := hExpDiff hba' haLe (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba')] at hba1; exact hba1)
          have h2 : a - b ≤ conK1Post q * (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba')] at hba
          nlinarith [Real.exp_pos (conK1Post q)]
      refine ⟨hB1, hB2, ?_⟩
      have hId : ampMul y - ampMul x = (localAmp (conK1Post q) (Real.log (n : ℝ)) y - localAmp (conK1Post q) (Real.log (n : ℝ)) x) * (y + 1) +
          localAmp (conK1Post q) (Real.log (n : ℝ)) x * (y - x) := by dsimp [ampMul]; ring
      rw [hId]
      have hT1 : |(localAmp (conK1Post q) (Real.log (n : ℝ)) y - localAmp (conK1Post q) (Real.log (n : ℝ)) x) * (y + 1)| ≤
          (2 * conK1Post q * (p.uMax + 1) * Real.exp (conK1Post q) * (Real.log (n : ℝ) / (n : ℝ))) * 320002 := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ y + 1)]
        exact mul_le_mul hADiff (by linarith : y + 1 ≤ 320002) (by linarith : 0 ≤ y + 1) (by have := conK1Post_pos q; have := p.huMax_ge1; positivity)
      have hT2 : |localAmp (conK1Post q) (Real.log (n : ℝ)) x * (y - x)| ≤
          Real.exp (conK1Post q) * ((p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) := by
        rw [abs_mul, abs_of_nonneg (by linarith [hAx.1])]
        have hS : (p.uMax + 1) / (n : ℝ) ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
          calc (p.uMax + 1) / (n : ℝ) = (p.uMax + 1) * (1 / (n : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by have := p.huMax_ge1; linarith)
        exact mul_le_mul hAx.2 (le_trans hxy hS) (abs_nonneg _) (Real.exp_pos _).le
      have hTri := abs_add_le ((localAmp (conK1Post q) (Real.log (n : ℝ)) y - localAmp (conK1Post q) (Real.log (n : ℝ)) x) * (y + 1))
        (localAmp (conK1Post q) (Real.log (n : ℝ)) x * (y - x))
      nlinarith [Real.exp_pos (conK1Post q), show 0 ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) by have := p.huMax_ge1; positivity]
    -- Product index `ι_W` covering `egloEClock`, `exp(K2 * (t - 2))`, placed `ampMul`, open state-1 `ampMul`, open state-0 `β₀`, and open `qSl` ratio!
    let ι_W := Fin 2 ⊕ {i // i ∈ r.template.placedSlots} ⊕
      ({i // i ∈ r.freeOpenSlots} × PaperBand1DirIdx p.R0) ⊕
      ({i // i ∈ r.freeOpenSlots} × PaperBand1DirIdx p.R0) ⊕ {i // i ∈ r.freeOpenSlots}
    let xW : ι_W → ℝ := fun e => match e with
      | Sum.inl ⟨0, _⟩ => egloEClock p n j
      | Sum.inl ⟨1, _⟩ => Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q)
      | Sum.inr (Sum.inl ⟨i, _⟩) => ampMul (concreteRhoCell n j (band3RegionResCell (r.template.region i)))
      | Sum.inr (Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩)) => if r.template.sig i d = true then ampMul (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d) else 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩))) => if r.template.sig i d = false then band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d) else 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 1
    let yW : ι_W → ℝ := fun e => match e with
      | Sum.inl ⟨0, _⟩ => egloEClock p n (j + 1)
      | Sum.inl ⟨1, _⟩ => Real.exp (conK2Post q * (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - 2 * conK2Post q)
      | Sum.inr (Sum.inl ⟨i, _⟩) => ampMul (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)))
      | Sum.inr (Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩)) => if r.template.sig i d = true then ampMul (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d) else 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨i, _⟩, d⟩))) => if r.template.sig i d = false then band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d) else 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, _⟩))) => concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
          concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))
    have hWCard : Fintype.card ι_W ≤ 3 + p.Mstk + 2 * K_op * D + K_op := by
      have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
      have hPlC : r.template.placedSlots.card ≤ p.Mstk := le_trans r.template.placedSlots_card_le hPL
      have hOpC : r.freeOpenSlots.card ≤ K_op := le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; dsimp [K_op]; omega)
      dsimp only [ι_W]; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have hDCard : (paperBand1DirFinset p.R0).card = D := (Fintype.card_coe _).symm
      have hMul : r.freeOpenSlots.card * D ≤ K_op * D := Nat.mul_le_mul_right D hOpC
      rw [hDCard, show 2 * K_op * D = K_op * D + K_op * D by ring]; omega
    have hExpK2Le1 : ∀ t ≤ Nat.floor (certMass * (n : ℝ)),
        Real.exp (conK2Post q * ((t : ℝ) / (n : ℝ)) - 2 * conK2Post q) ≤ 1 := fun t ht => by
      apply Real.exp_le_one_iff.mpr
      have ht2 : (t : ℝ) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hnPos]
        have h1 : (t : ℝ) ≤ certMass * (n : ℝ) := le_trans (by exact_mod_cast ht) (Nat.floor_le (by unfold certMass; positivity))
        have h2 : certMass ≤ 2 := by unfold certMass; norm_num
        nlinarith
      nlinarith [conK2Post_pos q]
    set B_W : ℝ := 320002 * Real.exp (conK1Post q)
    set δ_W : ℝ := (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * B_W + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ))
    have hBWGe1 : 1 ≤ B_W := by dsimp [B_W]; linarith [Real.one_le_exp (conK1Post_pos q).le]
    have hδW0 : 0 ≤ δ_W := by
      dsimp [δ_W, B_W, C_deltaQ]; unfold certAlphaDiscStepLip
      have := p.c0_pos; have := conK2Post_pos q; have := conK1Post_pos q; have := p.huMax_ge1; have := conPsiEff_ge_two; positivity
    have hWProdLip : |(∏ e : ι_W, yW e) - (∏ e : ι_W, xW e)| ≤
        ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) * B_W ^ (3 + p.Mstk + 2 * K_op * D + K_op) * δ_W := by
      have hL := finset_prod_lip (ι := ι_W) Finset.univ xW yW hBWGe1 hδW0
        (fun e _ => by
          rcases e with k2 | ⟨i, _⟩ | ⟨⟨i, _⟩, d⟩ | ⟨⟨i, _⟩, d⟩ | ⟨i, _⟩
          · fin_cases k2
            · dsimp [xW]; rw [abs_of_pos (egloEClock_pos p n j)]
              exact le_trans (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.2 hBWGe1
            · dsimp [xW]; rw [abs_of_pos (Real.exp_pos _)]; exact le_trans (hExpK2Le1 j hj.le) hBWGe1
          · have hR := hRhoLip (band3RegionResCell (r.template.region i))
            exact (hAmpLip hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 (le_trans hR.2.2.2.2 (div_le_div_of_nonneg_right (by linarith) hnPos.le))).1
          · dsimp [xW]; split_ifs
            · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d
              exact (hAmpLip hB.1 (by linarith [hB.2.1]) hB.2.2.1 (by linarith [hB.2.2.2.1]) hB.2.2.2.2.1).1
            · rw [abs_one]; exact hBWGe1
          · dsimp [xW]; split_ifs
            · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d
              rw [abs_of_nonneg hB.2.2.2.2.2.1]; exact le_trans hB.2.2.2.2.2.2.1 hBWGe1
            · rw [abs_one]; exact hBWGe1
          · dsimp [xW]; rw [abs_one]; exact hBWGe1)
        (fun e _ => by
          rcases e with k2 | ⟨i, _⟩ | ⟨⟨i, _⟩, d⟩ | ⟨⟨i, _⟩, d⟩ | ⟨i, _⟩
          · fin_cases k2
            · dsimp [yW]; rw [abs_of_pos (egloEClock_pos p n (j + 1))]
              exact le_trans (egloEClock_bounds p (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact Nat.succ_le_of_lt hj)).2.2 hBWGe1
            · dsimp [yW]; rw [abs_of_pos (Real.exp_pos _)]; exact le_trans (hExpK2Le1 (j + 1) (Nat.succ_le_of_lt hj)) hBWGe1
          · have hR := hRhoLip (band3RegionResCell (r.template.region i))
            exact (hAmpLip hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 (le_trans hR.2.2.2.2 (div_le_div_of_nonneg_right (by linarith) hnPos.le))).2.1
          · dsimp [yW]; split_ifs
            · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d
              exact (hAmpLip hB.1 (by linarith [hB.2.1]) hB.2.2.1 (by linarith [hB.2.2.2.1]) hB.2.2.2.2.1).2.1
            · rw [abs_one]; exact hBWGe1
          · dsimp [yW]; split_ifs
            · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d
              rw [abs_of_nonneg hB.2.2.2.2.2.2.2.1]; exact le_trans hB.2.2.2.2.2.2.2.2.1 hBWGe1
            · rw [abs_one]; exact hBWGe1
          · have hQ := hQSlLip (band3RegionResCell (r.template.region i))
            dsimp [yW]; rw [abs_of_nonneg hQ.1]; exact le_trans hQ.2.1 hBWGe1)
        (fun e _ => by
          rcases e with k2 | ⟨i, _⟩ | ⟨⟨i, _⟩, d⟩ | ⟨⟨i, _⟩, d⟩ | ⟨i, _⟩
          · fin_cases k2
            · dsimp [xW, yW]
              have hRat : egloEClock p n (j + 1) = Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * egloEClock p n j := by
                unfold egloEClock eClock egloPsiStep; rw [← Real.exp_add]; congr 1; push_cast; ring
              rw [hRat, show Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) * egloEClock p n j - egloEClock p n j =
                  (Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) - 1) * egloEClock p n j by ring, abs_mul, abs_of_pos (egloEClock_pos p n j)]
              have hArg0 : 0 ≤ p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := mul_nonneg p.c0_pos.le (div_nonneg hLogPos.le hnPos.le)
              have hArg1 : p.c0 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := by
                have h2 : 0 ≤ conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) := mul_nonneg (conK2Post_pos q).le (div_nonneg hLogPos.le hnPos.le)
                have h3 : (p.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := hK2Sm
                linarith
              have hC := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hArg1) hArg0 (by ring)
              simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hC
              have hE3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
              rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ)))])]
              have h1 : (Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) - 1) * egloEClock p n j ≤ 2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by
                have hExpLe : Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) - 1 ≤ 2 * (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) := by
                  nlinarith [hC, hE3, hArg0]
                have hE1 := (egloEClock_bounds p (k := j) (by omega : 1 < n) le_rfl (by dsimp only [p]; rw [certScheduleBaseActual_T]; exact hj.le)).2.2
                calc (Real.exp (p.c0 * (Real.log (n : ℝ) / (n : ℝ))) - 1) * egloEClock p n j
                    ≤ (2 * (p.c0 * (Real.log (n : ℝ) / (n : ℝ)))) * 1 := mul_le_mul hExpLe hE1 (egloEClock_pos p n j).le (by linarith)
                  _ = 2 * p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
              have hRest : 0 ≤ (2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * B_W + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) := by
                dsimp [B_W, C_deltaQ]; unfold certAlphaDiscStepLip; have := conK2Post_pos q; have := conK1Post_pos q; have := p.huMax_ge1; have := conPsiEff_ge_two; positivity
              dsimp [δ_W]; linarith
            · dsimp [xW, yW]
              have hRat : Real.exp (conK2Post q * (((j + 1 : ℕ) : ℝ) / (n : ℝ)) - 2 * conK2Post q) =
                  Real.exp (conK2Post q / (n : ℝ)) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              rw [hRat, show Real.exp (conK2Post q / (n : ℝ)) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q) -
                  Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q) =
                  (Real.exp (conK2Post q / (n : ℝ)) - 1) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q) by ring,
                  abs_mul, abs_of_pos (Real.exp_pos _)]
              have hArg0 : 0 ≤ conK2Post q / (n : ℝ) := div_nonneg (conK2Post_pos q).le hnPos.le
              have hArg1 : conK2Post q / (n : ℝ) ≤ 1 := by
                have h1 : conK2Post q / (n : ℝ) ≤ conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) := by
                  calc conK2Post q / (n : ℝ) = conK2Post q * (1 / (n : ℝ)) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (conK2Post_pos q).le
                have h2 : 0 ≤ p.c0 * (Real.log (n : ℝ) / (n : ℝ)) := mul_nonneg p.c0_pos.le (div_nonneg hLogPos.le hnPos.le)
                have h3 : (p.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 := hK2Sm
                linarith
              have hC := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hArg1) hArg0 (by ring)
              simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hC
              have hE3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
              rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (conK2Post q / (n : ℝ))])]
              have h1 : (Real.exp (conK2Post q / (n : ℝ)) - 1) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q) ≤
                  2 * conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) := by
                have hExpLe : Real.exp (conK2Post q / (n : ℝ)) - 1 ≤ 2 * (conK2Post q / (n : ℝ)) := by
                  nlinarith [hC, hE3, hArg0]
                have hA := hExpK2Le1 j hj.le
                have hB : 2 * (conK2Post q / (n : ℝ)) ≤ 2 * conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) := by
                  calc 2 * (conK2Post q / (n : ℝ)) = 2 * conK2Post q * (1 / (n : ℝ)) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by have := conK2Post_pos q; positivity)
                calc (Real.exp (conK2Post q / (n : ℝ)) - 1) * Real.exp (conK2Post q * ((j : ℝ) / (n : ℝ)) - 2 * conK2Post q)
                    ≤ (2 * (conK2Post q / (n : ℝ))) * 1 := mul_le_mul hExpLe hA (Real.exp_pos _).le (by linarith)
                  _ = 2 * (conK2Post q / (n : ℝ)) := mul_one _
                  _ ≤ 2 * conK2Post q * (Real.log (n : ℝ) / (n : ℝ)) := hB
              have hRest : 0 ≤ (2 * p.c0 + (2 * conK1Post q + 1) * (p.uMax + 1) * B_W + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) := by
                dsimp [B_W, C_deltaQ]; unfold certAlphaDiscStepLip; have := p.c0_pos; have := conK1Post_pos q; have := p.huMax_ge1; have := conPsiEff_ge_two; positivity
              dsimp [δ_W]; linarith
          · have hR := hRhoLip (band3RegionResCell (r.template.region i))
            have hA := (hAmpLip hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1 (le_trans hR.2.2.2.2 (div_le_div_of_nonneg_right (by linarith) hnPos.le))).2.2
            have hRest : 0 ≤ (2 * p.c0 + 2 * conK2Post q + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) := by
              dsimp [C_deltaQ]; unfold certAlphaDiscStepLip; have := p.c0_pos; have := conK2Post_pos q; have := conPsiEff_ge_two; positivity
            dsimp [xW, yW, δ_W, B_W] at hA ⊢; linarith
          · dsimp [xW, yW]; split_ifs
            · have hB := hBetaLip (band3RegionResCell (r.template.region i)) d
              have hA := (hAmpLip hB.1 (by linarith [hB.2.1]) hB.2.2.1 (by linarith [hB.2.2.2.1]) hB.2.2.2.2.1).2.2
              have hRest : 0 ≤ (2 * p.c0 + 2 * conK2Post q + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) := by
                dsimp [C_deltaQ]; unfold certAlphaDiscStepLip; have := p.c0_pos; have := conK2Post_pos q; have := conPsiEff_ge_two; positivity
              dsimp [δ_W, B_W] at hA ⊢; linarith
            · rw [sub_self, abs_zero]; exact hδW0
          · dsimp [xW, yW]; split_ifs
            · have hB := (hBetaLip (band3RegionResCell (r.template.region i)) d).2.2.2.2.2.2.2.2.2
              have hS : (p.uMax + 1) / (n : ℝ) ≤ (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) := by
                calc (p.uMax + 1) / (n : ℝ) = (p.uMax + 1) * (1 / (n : ℝ)) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hInvN (by have := p.huMax_ge1; linarith)
              have h1 : (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (2 * conK1Post q + 1) * (p.uMax + 1) * B_W * (Real.log (n : ℝ) / (n : ℝ)) := by
                have hFac : 1 ≤ (2 * conK1Post q + 1) * B_W := by have := conK1Post_pos q; nlinarith [hBWGe1]
                calc (p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ))
                    = 1 * ((p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) := (one_mul _).symm
                  _ ≤ ((2 * conK1Post q + 1) * B_W) * ((p.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ))) :=
                      mul_le_mul_of_nonneg_right hFac (by have := p.huMax_ge1; positivity)
                  _ = _ := by ring
              have hRest : 0 ≤ (2 * p.c0 + 2 * conK2Post q + C_deltaQ) * (Real.log (n : ℝ) / (n : ℝ)) := by
                dsimp [C_deltaQ]; unfold certAlphaDiscStepLip; have := p.c0_pos; have := conK2Post_pos q; have := conPsiEff_ge_two; positivity
              dsimp [δ_W]; linarith
            · rw [sub_self, abs_zero]; exact hδW0
          · have hQ := (hQSlLip (band3RegionResCell (r.template.region i))).2.2
            have hRest : 0 ≤ (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * B_W) * (Real.log (n : ℝ) / (n : ℝ)) := by
              dsimp [B_W]; have := p.c0_pos; have := conK2Post_pos q; have := conK1Post_pos q; have := p.huMax_ge1; positivity
            dsimp [xW, yW, δ_W]; linarith)
      rw [Finset.card_univ] at hL
      have h1 : (Fintype.card ι_W : ℝ) ≤ ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) := by exact_mod_cast hWCard
      have h2 : B_W ^ Fintype.card ι_W ≤ B_W ^ (3 + p.Mstk + 2 * K_op * D + K_op) := pow_le_pow_right₀ hBWGe1 hWCard
      exact le_trans hL (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hδW0)
    -- Express `conResWCrit q r j` and `conResWCrit q r (j + 1)` via `∏ xW` and `∏ yW`!
    have hWEq : conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j =
        (conBeta0Inv * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) * (∏ e : ι_W, xW e) ∧
        conResWCrit q hn M_dir RB2 R_bdy hm D₀ r (j + 1) =
        (conBeta0Inv * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) * (∏ e : ι_W, yW e) := by
      have hProdF : ∀ (b : Bool) (g : Fin (2 * r.pathLen + 1) → PaperBand1DirIdx p.R0 → ℝ),
          (∏ i : {i // i ∈ r.freeOpenSlots}, ∏ d : PaperBand1DirIdx p.R0, if r.template.sig i.1 d = b then g i.1 d else 1) =
          ∏ i ∈ r.freeOpenSlots, ∏ d ∈ Finset.univ.filter (fun d => r.template.sig i d = b), g i d := fun b g => by
        rw [Finset.prod_coe_sort r.freeOpenSlots (fun i => ∏ d : PaperBand1DirIdx p.R0, if r.template.sig i d = b then g i d else 1)]
        refine Finset.prod_congr rfl fun i _ => (Finset.prod_filter _ _).symm
      have hQCancel : (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) *
          (∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
            concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i))) =
          ∏ i ∈ r.freeOpenSlots, concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => mul_div_cancel₀ _ (Real.exp_pos _).ne'
      have hExp2 : ∀ t : ℕ, Real.exp (2 * conK2Post q) * Real.exp (conK2Post q * ((t : ℝ) / (n : ℝ)) - 2 * conK2Post q) =
          Real.exp (conK2Post q * ((t : ℝ) / (n : ℝ))) := fun t => by rw [← Real.exp_add]; congr 1; ring
      constructor
      · dsimp only [ι_W]; rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
          Fin.prod_univ_two, Fintype.prod_prod_type, Fintype.prod_prod_type]
        simp only [xW, Finset.prod_const_one, mul_one]
        rw [Finset.prod_coe_sort r.template.placedSlots (fun i => ampMul (concreteRhoCell n j (band3RegionResCell (r.template.region i)))),
            hProdF true (fun i d => ampMul (concreteBeta1Cell M_dir n j (band3RegionResCell (r.template.region i)) d)),
            hProdF false (fun i d => band1Beta0Step M_dir n j d.1 ((band3RegionResCell (r.template.region i)).band1Band d))]
        unfold conResWCrit conResPostGVVScaleExact conBeta0Prod; dsimp only [ampMul]
        rw [← hExp2 j]; ring
      · dsimp only [ι_W]; rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
          Fin.prod_univ_two, Fintype.prod_prod_type, Fintype.prod_prod_type]
        simp only [yW]
        rw [Finset.prod_coe_sort r.template.placedSlots (fun i => ampMul (concreteRhoCell n (j + 1) (band3RegionResCell (r.template.region i)))),
            hProdF true (fun i d => ampMul (concreteBeta1Cell M_dir n (j + 1) (band3RegionResCell (r.template.region i)) d)),
            hProdF false (fun i d => band1Beta0Step M_dir n (j + 1) d.1 ((band3RegionResCell (r.template.region i)).band1Band d)),
            Finset.prod_coe_sort r.freeOpenSlots (fun i => concreteQSlCell hn M_dir RB2 (j + 1) (band3RegionResCell (r.template.region i)) /
              concreteQSlCell hn M_dir RB2 j (band3RegionResCell (r.template.region i)))]
        unfold conResWCrit conResPostGVVScaleExact conBeta0Prod conResVScale; dsimp only [ampMul]
        rw [← hExp2 (j + 1), ← hQCancel]; ring
    rw [hWEq.1, hWEq.2, ← mul_sub, abs_mul]
    have hL1 : (egloL n) ^ (-(3 * (q.Mfac : ℝ))) ≤ 1 := by
      have hLg1 : 1 ≤ egloL n := by unfold egloL; rw [Real.one_le_sqrt]; exact hLogGe1
      exact Real.rpow_le_one_of_one_le_of_nonpos hLg1 (by linarith [Nat.cast_nonneg (α := ℝ) q.Mfac])
    have hPrePos : 0 ≤ conBeta0Inv * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
      have := conBeta0Inv_pos; have := egloL_pos (by omega : 2 ≤ n); have := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j; positivity
    rw [abs_of_nonneg hPrePos]
    have hPreLe : conBeta0Inv * (egloL n) ^ (-(3 * (q.Mfac : ℝ))) * Real.exp (2 * conK2Post q) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j ≤
        conBeta0Inv * Real.exp (2 * conK2Post q) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
      have h1 := mul_le_mul_of_nonneg_left hL1 conBeta0Inv_pos.le; rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j).le
    have hM := mul_le_mul hPreLe hWProdLip (abs_nonneg _) (by have := conBeta0Inv_pos; have := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j; positivity)
    dsimp only [C_lip_W, δ_W, B_W] at hM ⊢; linarith
  -- Combine `hVRefDiff`, `hFVDiff`, and `hWDiff`!
  have hBarDiff : |conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j| ≤
      ((1 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W) * (Real.log (n : ℝ) / (n : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
    unfold conResBarrierExact
    have hEq : (conResFV n (j + 1) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) + 2 * conResWCrit q hn M_dir RB2 R_bdy hm D₀ r (j + 1)) -
        (conResFV n j * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j + 2 * conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j) =
        (conResFV n (j + 1) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResFV n j * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j) +
        2 * (conResWCrit q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j) := by ring
    rw [hEq]
    have hTri := abs_add_le (conResFV n (j + 1) * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResFV n j * conResVScaleExact hn M_dir RB2 R_bdy hm D₀ r j)
      (2 * (conResWCrit q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResWCrit q hn M_dir RB2 R_bdy hm D₀ r j))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hTri
    linarith
  dsimp only [C_det]; linarith

/-- Observable global bad-step predicate: more than `D + 2 D (4 R_0 + 1) C_dir + (ln n)^2` Band-1 lines change state in step `j`. -/
def conBadBand1Lines {n N : ℕ} (j : ℕ) (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  let p := certScheduleBaseActual
  let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  let st' := ω ⟨j + 1, Nat.succ_lt_succ hj⟩
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  (D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + (Real.log (n : ℝ)) ^ 2 <
    ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => st'.lineState l ≠ st.lineState l).card : ℝ)

/-- Observable set of sites deleted purely by thinning between `st` and `st'`. -/
noncomputable def obsThinnedSites {n R0 : ℕ}
    (st st' : FullProcessState n (PaperBand1LineIdx n R0)) : Finset (Fin n × Fin n) :=
  (st.openSet \ st'.openSet).filter fun u =>
    (∀ w ∈ st'.placed \ st.placed, u ∉ geometricBlocked st.placed w) ∧
    (∀ d : PaperBand1DirIdx R0, st'.lineState (band1LineOfPtDir d u) = st.lineState (band1LineOfPtDir d u))

/-- Observable per-`r` bad-thinning-step predicate on path `ω`. -/
noncomputable def conBadThinStep {n N M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (C_stk1 C_con P_thin_max : ℝ)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (j : ℕ) (hj : j < N)
    (ω : Fin (N + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) : Prop :=
  let p := certScheduleBaseActual
  let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  let st' := ω ⟨j + 1, Nat.succ_lt_succ hj⟩
  let D := Fintype.card (PaperBand1DirIdx p.R0)
  let m := r.freeOpenSlots.card
  let vSc0 := conResVScale hn M_dir RB2 R_bdy hm D₀ r j
  let F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
  let N_u : (Fin n × Fin n) → ℝ := fun u => ((F_pl.filter fun f => ∃ i ∈ r.freeOpenSlots, f i = u).card : ℝ)
  let M_w : ℝ := ((m : ℝ) + 1) * (40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ)) * vSc0
  let E_cap : ℝ := (m : ℝ) * P_thin_max * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0)
  2 * E_cap + M_w * (Real.log (n : ℝ)) ^ 2 < ∑ u ∈ obsThinnedSites st st', N_u u

set_option maxHeartbeats 1600000 in
/-- Conditional probability bound `P(conBadBand1Lines j | ℱ_j) ≤ exp(-(ln n)^2)`! -/
theorem condProb_conBadBand1Lines_le {n M_dir RB2 j : ℕ}
    (hn8 : 8 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    μ.condExp ℱ j (fun ω' => if conBadBand1Lines j hj ω' then (1 : ℝ) else 0) ω ≤ Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
  intro p hn N spec μ ℱ
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  have hEq : μ.condExp ℱ j (fun ω' => if conBadBand1Lines j hj ω' then (1 : ℝ) else 0) ω =
      μ.condExp ℱ j (fun ω' => if (D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + (Real.log (n : ℝ)) ^ 2 <
        ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩).lineState l ≠ st.lineState l).card : ℝ)
        then (1 : ℝ) else 0) ω := by
    rw [← sub_eq_zero, ← finProb_condExp_sub μ ℱ j]
    refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
    have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
    unfold conBadBand1Lines; dsimp only; rw [hAtJ, sub_self]
  rw [hEq, fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
    (fun s => if (D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + (Real.log (n : ℝ)) ^ 2 <
      ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.lineState l ≠ st.lineState l).card : ℝ) then (1 : ℝ) else 0) ω hFib hNotAb hNonempty]
  -- Bound `∑_l pVirt l ≤ D * (4 R0 + 1) * Cdir`!
  have hPVirtSum : ∑ l : PaperBand1LineIdx n p.R0, pVirtOfState spec j st l ≤ (D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir := by
    have hEach : ∀ l : PaperBand1LineIdx n p.R0, pVirtOfState spec j st l ≤ p.Cdir / (n : ℝ) := fun l =>
      le_trans (pVirtOfState_le_targetRate spec j st l (band1BlockTargetRate_nonneg _ _ _ _ _))
        (band1BlockTargetRate_le_Cdir_div_n hn hM hDiv80k hMSize hnSize hj.le l.dirIdx _)
    have hCardL : (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) ≤ (D : ℝ) * ((4 * (p.R0 : ℝ) + 1) * (n : ℝ)) := by
      have hC : Fintype.card (PaperBand1LineIdx n p.R0) = D * (4 * p.R0 * n + 1) := by
        unfold PaperBand1LineIdx paperBand1LineFinset
        rw [Fintype.card_coe, Finset.card_product, Int.card_Icc]
        have hEq1 : (2 * (p.R0 : ℤ) * (n : ℤ) + 1 - -(2 * (p.R0 : ℤ) * (n : ℤ))).toNat = 4 * p.R0 * n + 1 := by
          rw [show (2 * (p.R0 : ℤ) * (n : ℤ) + 1 - -(2 * (p.R0 : ℤ) * (n : ℤ))) = ((4 * p.R0 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        rw [hEq1]; dsimp only [D]; rw [Fintype.card_coe]
      rw [hC]; push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
    calc ∑ l : PaperBand1LineIdx n p.R0, pVirtOfState spec j st l
        ≤ ∑ _l : PaperBand1LineIdx n p.R0, (p.Cdir / (n : ℝ)) := Finset.sum_le_sum fun l _ => hEach l
      _ = (Fintype.card (PaperBand1LineIdx n p.R0) : ℝ) * (p.Cdir / (n : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((D : ℝ) * ((4 * (p.R0 : ℝ) + 1) * (n : ℝ))) * (p.Cdir / (n : ℝ)) := mul_le_mul_of_nonneg_right hCardL (by have := p.Cdir_pos; positivity)
      _ = (D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir := by field_simp [hnPos.ne'] <;> ring
  -- On every `s : OneStepOutcome`, changed lines `≤ D + #{l | s.2.1 l = true}`!
  have hChgLe : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
      ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 =>
        (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).lineState l ≠ st.lineState l).card : ℝ) ≤
      (D : ℝ) + ∑ l : PaperBand1LineIdx n p.R0, if s.2.1 l = true then (1 : ℝ) else 0 := fun s => by
    have hSub : (Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 =>
          (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).lineState l ≠ st.lineState l) ⊆
        (Finset.univ.image fun d : PaperBand1DirIdx p.R0 => band1LineOfPtDir d s.1) ∪
        (Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.2.1 l = true) := by
      intro l hl; have hNe := (Finset.mem_filter.mp hl).2
      by_cases hw : s.1 ∈ spec.linePts l
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l.dirIdx, Finset.mem_univ _, ((mem_latticeLinePts_iff_eq_band1LineOfPtDir l s.1).mp hw).symm⟩)
      · by_cases hv : s.2.1 l = true
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        · exfalso; apply hNe; unfold stepFromCoins; dsimp only
          rw [if_neg (fun h => hv h.2.2), if_neg hw]
    have hImg : ((Finset.univ.image fun d : PaperBand1DirIdx p.R0 => band1LineOfPtDir d s.1).card : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast le_trans Finset.card_image_le (by rw [Finset.card_univ])
    have hFlt : ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.2.1 l = true).card : ℝ) =
        ∑ l : PaperBand1LineIdx n p.R0, if s.2.1 l = true then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hU : (((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 =>
        (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).lineState l ≠ st.lineState l).card : ℝ)) ≤
        ((Finset.univ.image fun d : PaperBand1DirIdx p.R0 => band1LineOfPtDir d s.1).card : ℝ) +
        ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.2.1 l = true).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
    linarith
  -- Factor `oneStepWeight` and apply `weighted_bern_chernoff_le` on `s.2.1`!
  have hMono : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        (if (D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + (Real.log (n : ℝ)) ^ 2 <
          ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).lineState l ≠ st.lineState l).card : ℝ)
          then (1 : ℝ) else 0)) ≤
      ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        if 2 * (∑ l : PaperBand1LineIdx n p.R0, (1 : ℝ) * pVirtOfState spec j st l) + 1 * (Real.log (n : ℝ)) ^ 2 ≤
          ∑ l : PaperBand1LineIdx n p.R0, if s.2.1 l = true then (1 : ℝ) else 0 then oneStepWeight spec j st s else 0 := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hW0 := oneStepWeight_nonneg spec j st s
    split_ifs with h1 h2
    · linarith
    · exfalso; apply h2; simp only [one_mul]; linarith [hChgLe s, hPVirtSum]
    · rw [mul_zero]; exact hW0
    · rw [mul_zero]
  have hMargV : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        if 2 * (∑ l : PaperBand1LineIdx n p.R0, (1 : ℝ) * pVirtOfState spec j st l) + 1 * (Real.log (n : ℝ)) ^ 2 ≤
          ∑ l : PaperBand1LineIdx n p.R0, if s.2.1 l = true then (1 : ℝ) else 0 then oneStepWeight spec j st s else 0) =
      ∑ v : PaperBand1LineIdx n p.R0 → Bool,
        if 2 * (∑ l : PaperBand1LineIdx n p.R0, (1 : ℝ) * pVirtOfState spec j st l) + 1 * (Real.log (n : ℝ)) ^ 2 ≤
          ∑ l : PaperBand1LineIdx n p.R0, if v l = true then (1 : ℝ) else 0 then bernWeight (pVirtOfState spec j st) v else 0 := by
    let g : (PaperBand1LineIdx n p.R0 → Bool) → ℝ := fun v =>
      if 2 * (∑ l : PaperBand1LineIdx n p.R0, (1 : ℝ) * pVirtOfState spec j st l) + 1 * (Real.log (n : ℝ)) ^ 2 ≤
        ∑ l : PaperBand1LineIdx n p.R0, if v l = true then (1 : ℝ) else 0 then 1 else 0
    have hL : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          if 2 * (∑ l : PaperBand1LineIdx n p.R0, (1 : ℝ) * pVirtOfState spec j st l) + 1 * (Real.log (n : ℝ)) ^ 2 ≤
            ∑ l : PaperBand1LineIdx n p.R0, if s.2.1 l = true then (1 : ℝ) else 0 then oneStepWeight spec j st s else 0) =
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * g s.2.1 :=
      Finset.sum_congr rfl fun s _ => by dsimp only [g]; split_ifs <;> ring
    have hR : (∑ v : PaperBand1LineIdx n p.R0 → Bool,
          if 2 * (∑ l : PaperBand1LineIdx n p.R0, (1 : ℝ) * pVirtOfState spec j st l) + 1 * (Real.log (n : ℝ)) ^ 2 ≤
            ∑ l : PaperBand1LineIdx n p.R0, if v l = true then (1 : ℝ) else 0 then bernWeight (pVirtOfState spec j st) v else 0) =
        ∑ v : PaperBand1LineIdx n p.R0 → Bool, bernWeight (pVirtOfState spec j st) v * g v :=
      Finset.sum_congr rfl fun v _ => by dsimp only [g]; split_ifs <;> ring
    rw [hL, hR, sum_oneStepWeight_virt spec j st hNonempty g]
  refine le_trans hMono (hMargV ▸ weighted_bern_chernoff_le (pVirtOfState spec j st) (fun _ => (1 : ℝ)) zero_lt_one (sq_nonneg _)
    (fun l => by unfold pVirtOfState virtualHitProb; split_ifs <;> simp [le_max_left, min_le_left]) (fun _ => ⟨zero_le_one, le_rfl⟩))

set_option maxHeartbeats 1600000 in
/-- Conditional probability bound `P(conBadThinStep r j | ℱ_j) ≤ exp(-(ln n)^2)`! -/
theorem condProb_conBadThinStep_le
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_con P_thin_max : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con) (hPthinNN : 0 ≤ P_thin_max)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hThinLe : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      pThinOfState (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1)
        j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩) u ≤ P_thin_max)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNotRet : ¬ conResRetired r j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    μ.condExp ℱ j (fun ω' => if conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω' then (1 : ℝ) else 0) ω ≤
      Real.exp (-((Real.log (n : ℝ)) ^ 2)) := by
  intro p hn N spec μ ℱ
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set D := Fintype.card (PaperBand1DirIdx p.R0)
  set m := r.freeOpenSlots.card
  set vSc0 := conResVScale hn M_dir RB2 R_bdy hm D₀ r j
  set F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
  let N_u : (Fin n × Fin n) → ℝ := fun u => ((F_pl.filter fun f => ∃ i ∈ r.freeOpenSlots, f i = u).card : ℝ)
  set M_w : ℝ := ((m : ℝ) + 1) * (40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ)) * vSc0
  set E_cap : ℝ := (m : ℝ) * P_thin_max * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0)
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRet
  have hOpenLive := hRetEx.1; have hBdyLive := hRetEx.2
  have hVS0 : 0 < vSc0 := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j
  have hMwPos : 0 < M_w := by
    have hCw : (0 : ℝ) < max 64 C_stk1 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hRB2P : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
    dsimp [M_w]; positivity
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  -- Bound `N_u u ≤ M_w` for EVERY `u : Fin n × Fin n` via `card_conBase_band1_pin_le` on `d₀ = (1, 0)`!
  let d₀ : PaperBand1DirIdx p.R0 := ⟨(1, 0), by
    unfold paperBand1DirFinset
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩⟩, Or.inl ⟨Nat.succ_le_of_lt p.R0_pos, Or.inl rfl⟩⟩⟩
  have hNuLe : ∀ u : Fin n × Fin n, 0 ≤ N_u u ∧ N_u u ≤ M_w := fun u => by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun t => r.template.midPlaced t = true
    have hSub : F_pl.filter (fun f => ∃ i ∈ r.freeOpenSlots, f i = u) ⊆ r.freeOpenSlots.biUnion fun iStar =>
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          f iStar ∈ latticeLinePts (band1LineOfPtDir d₀ u).dir (band1LineOfPtDir d₀ u).toLatticeIntercept := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfPl, iStar, hiStar, hfEq⟩
      rcases Finset.mem_filter.mp hfPl with ⟨hfG, hfPlA, hfOpA⟩
      refine Finset.mem_biUnion.mpr ⟨iStar, hiStar, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hfEq ▸ mem_latticeLinePts_band1LineOfPtDir d₀ u⟩⟩
      unfold IsSlotActiveAt; by_cases hP : ∃ t ∈ P_old, i = midSlot t
      · rw [if_pos hP]; rcases hP with ⟨t, ht, rfl⟩
        exact hfPlA (midSlot t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp ht).2⟩)
      · rw [if_neg hP]
        refine hfOpA i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
        unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
        · by_contra hT; push Not at hT
          exact hP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        · rfl
    have hEachI : ∀ iStar ∈ r.freeOpenSlots,
        (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
            f iStar ∈ latticeLinePts (band1LineOfPtDir d₀ u).dir (band1LineOfPtDir d₀ u).toLatticeIntercept).card : ℝ) ≤
        (40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ)) * vSc0 := fun iStar hiStar => by
      have hB := card_conBase_band1_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
        hCstk1 hInvSt hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi r (by cases r <;> exact hBdyLive) P_old iStar
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiStar).2, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨t, ht, rfl⟩; have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiStar).1).2; rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp ht).2] at hF; cases hF)
        (fun i hi hNP => by
          refine hOpenLive i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
          unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
          · by_contra hT; push Not at hT
            exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rfl) (band1LineOfPtDir d₀ u)
      have hSc := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm r
      have hP0 : 0 ≤ (40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ)) := by
        have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
      calc _ ≤ ((40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ))) * (conResGeoFloor r * ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) := by linarith [hB]
        _ ≤ ((40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ))) * vSc0 := mul_le_mul_of_nonneg_left hSc hP0
    have hU : N_u u ≤ ∑ iStar ∈ r.freeOpenSlots, (40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ)) * vSc0 := by
      dsimp only [N_u]
      exact le_trans (by exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le) (Finset.sum_le_sum hEachI)
    rw [Finset.sum_const, nsmul_eq_mul] at hU
    dsimp [M_w]; nlinarith [show 0 ≤ (40000 * (max 64 C_stk1) ^ M) * (1 / (RB2 : ℝ)) * vSc0 by
      have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity]
  -- Bound `∑ u, N_u u * pThin u ≤ E_cap` (since `N_u u = 0` for `u ∉ st.openSet` and `∑ u, N_u u ≤ m * |F_pl|`)!
  have hFplCard : (F_pl.card : ℝ) ≤ (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0 :=
    conRes_Fpl_card_le (by omega) hm hCcon st hConSame r hOpenLive (by cases r <;> exact hBdyLive)
  have hExpLe : (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) ≤ E_cap := by
    have hSumNu : (∑ u : Fin n × Fin n, N_u u) ≤ (m : ℝ) * (F_pl.card : ℝ) := by
      have hSwap : (∑ u : Fin n × Fin n, N_u u) = ∑ f ∈ F_pl, ∑ u : Fin n × Fin n, if ∃ i ∈ r.freeOpenSlots, f i = u then (1 : ℝ) else 0 := by
        have h1 : ∀ u : Fin n × Fin n, N_u u = ∑ f ∈ F_pl, if ∃ i ∈ r.freeOpenSlots, f i = u then (1 : ℝ) else 0 := fun u => by
          dsimp only [N_u]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp_rw [h1]; exact Finset.sum_comm
      rw [hSwap]
      calc _ ≤ ∑ _f ∈ F_pl, (m : ℝ) := by
            refine Finset.sum_le_sum fun f _ => ?_
            have hSub : (Finset.univ.filter fun u => ∃ i ∈ r.freeOpenSlots, f i = u) ⊆ r.freeOpenSlots.image f := fun u hu => by
              rcases (Finset.mem_filter.mp hu).2 with ⟨i, hi, rfl⟩; exact Finset.mem_image_of_mem f hi
            have hC : ((Finset.univ.filter fun u => ∃ i ∈ r.freeOpenSlots, f i = u).card : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_image_le
            rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (m : ℝ) * (F_pl.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc ∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u
        ≤ ∑ u : Fin n × Fin n, N_u u * P_thin_max := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu : u ∈ st.openSet
          · exact mul_le_mul_of_nonneg_left (hThinLe u hu) (hNuLe u).1
          · have hNu0 : N_u u = 0 := by
              dsimp [N_u]; rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              rintro f hf ⟨i, hi, rfl⟩; exact hu ((Finset.mem_filter.mp hf).2.2 i hi)
            rw [hNu0, zero_mul, zero_mul]
      _ = (∑ u : Fin n × Fin n, N_u u) * P_thin_max := by rw [Finset.sum_mul]
      _ ≤ ((m : ℝ) * (F_pl.card : ℝ)) * P_thin_max := mul_le_mul_of_nonneg_right hSumNu hPthinNN
      _ ≤ ((m : ℝ) * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0)) * P_thin_max :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFplCard (Nat.cast_nonneg m)) hPthinNN
      _ = E_cap := by dsimp [E_cap]; ring
  -- On every `s` with `s.1 ∈ st.openSet`, `obsThinnedSites st next ⊆ {u | s.2.2 u = true}`!
  have hObsSub : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ∈ st.openSet →
      obsThinnedSites st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) ⊆ Finset.univ.filter fun u => s.2.2 u = true := fun s hwO u hu => by
    rcases Finset.mem_filter.mp hu with ⟨huSdiff, hNoGB, hNoLine⟩
    rcases Finset.mem_sdiff.mp huSdiff with ⟨huOp, huNotOp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hF; have hTF : s.2.2 u = false := Bool.eq_false_iff.mpr hF
    apply huNotOp
    refine (stepFromCoins_site_open_iff spec (fun _ => rfl) (fun _ _ _ h => h.2.2.2.1) st hInv1 huOp hwO s.2.1 s.2.2).mpr ⟨?_, hTF, ?_⟩
    · intro hB23
      have hSub := (Finset.mem_inter.mp (band23KillerSet_subset_open_geomBlocked_gen spec (fun _ _ _ h => h.2.2.2.1) st u hB23)).2
      have hwSdiff : s.1 ∈ (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2).placed \ st.placed :=
        Finset.mem_sdiff.mpr ⟨by unfold stepFromCoins; exact Finset.mem_insert_self _ _, Finset.disjoint_left.mp hDisj hwO⟩
      apply hNoGB s.1 hwSdiff
      rcases (Finset.mem_filter.mp hSub).2 with rfl | ⟨p₀, hpPl, hCol⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
    · intro d hSig1 hHit
      have hSt1 : st.lineState (band1LineOfPtDir d u) = 1 := by unfold siteStateSig at hSig1; exact of_decide_eq_true_any _ hSig1
      have hLt2 : (st.lineState (band1LineOfPtDir d u)).1 < 2 := by rw [hSt1]; decide
      have hEqL := hNoLine d
      unfold stepFromCoins at hEqL; dsimp only at hEqL
      rcases hHit with hwL | hvT
      · rw [if_neg (fun h => h.2.1 hwL), if_pos hwL, hSt1] at hEqL
        exact absurd hEqL (by unfold bumpLineState; decide)
      · by_cases hwL : s.1 ∈ spec.linePts (band1LineOfPtDir d u)
        · rw [if_neg (fun h => h.2.1 hwL), if_pos hwL, hSt1] at hEqL
          exact absurd hEqL (by unfold bumpLineState; decide)
        · rw [if_pos ⟨hLt2, hwL, hvT⟩, if_neg hwL, hSt1] at hEqL
          exact absurd hEqL (by unfold bumpLineState; decide)
  -- Rewrite condExp via `oneStepWeight` and apply `weighted_bern_chernoff_le` on `s.2.2`!
  have hEq : μ.condExp ℱ j (fun ω' => if conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) hn hm C_stk1 C_con P_thin_max r j hj ω' then (1 : ℝ) else 0) ω =
      μ.condExp ℱ j (fun ω' => if 2 * E_cap + M_w * (Real.log (n : ℝ)) ^ 2 < ∑ u ∈ obsThinnedSites st (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩), N_u u
        then (1 : ℝ) else 0) ω := by
    rw [← sub_eq_zero, ← finProb_condExp_sub μ ℱ j]
    refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
    have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
    unfold conBadThinStep; dsimp only; rw [hAtJ, sub_self]
  rw [hEq, fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
    (fun s => if 2 * E_cap + M_w * (Real.log (n : ℝ)) ^ 2 < ∑ u ∈ obsThinnedSites st s, N_u u then (1 : ℝ) else 0) ω hFib hNotAb hNonempty]
  have hMono : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        (if 2 * E_cap + M_w * (Real.log (n : ℝ)) ^ 2 < ∑ u ∈ obsThinnedSites st (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2), N_u u
          then (1 : ℝ) else 0)) ≤
      ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
          ∑ u : Fin n × Fin n, if s.2.2 u = true then N_u u else 0 then oneStepWeight spec j st s else 0 := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hW0 := oneStepWeight_nonneg spec j st s
    by_cases hwO : s.1 ∈ st.openSet
    · split_ifs with h1 h2
      · linarith
      · exfalso; apply h2
        have hSub := Finset.sum_le_sum_of_subset_of_nonneg (hObsSub s hwO) fun u _ _ => (hNuLe u).1
        rw [Finset.sum_filter] at hSub; linarith [hExpLe]
      · rw [mul_zero]; exact hW0
      · rw [mul_zero]
    · have hWZ : oneStepWeight spec j st s = 0 := by
        unfold oneStepWeight oneStepPickProb
        have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
        rw [hP0, zero_mul, zero_mul]
      simp [hWZ]
  have hMargT : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
        if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
          ∑ u : Fin n × Fin n, if s.2.2 u = true then N_u u else 0 then oneStepWeight spec j st s else 0) =
      ∑ t : (Fin n × Fin n) → Bool,
        if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
          ∑ u : Fin n × Fin n, if t u = true then N_u u else 0 then bernWeight (pThinOfState spec j st) t else 0 := by
    let g : ((Fin n × Fin n) → Bool) → ℝ := fun t =>
      if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
        ∑ u : Fin n × Fin n, if t u = true then N_u u else 0 then 1 else 0
    have hL : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
          if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
            ∑ u : Fin n × Fin n, if s.2.2 u = true then N_u u else 0 then oneStepWeight spec j st s else 0) =
        ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * g s.2.2 :=
      Finset.sum_congr rfl fun s _ => by dsimp only [g]; split_ifs <;> ring
    have hR : (∑ t : (Fin n × Fin n) → Bool,
          if 2 * (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) + M_w * (Real.log (n : ℝ)) ^ 2 ≤
            ∑ u : Fin n × Fin n, if t u = true then N_u u else 0 then bernWeight (pThinOfState spec j st) t else 0) =
        ∑ t : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j st) t * g t :=
      Finset.sum_congr rfl fun t _ => by dsimp only [g]; split_ifs <;> ring
    rw [hL, hR, sum_oneStepWeight_thin spec j st hNonempty g]
  refine le_trans hMono (hMargT ▸ weighted_bern_chernoff_le (pThinOfState spec j st) N_u hMwPos (sq_nonneg _)
    (fun u => by unfold pThinOfState; split_ifs <;> simp [le_max_left, min_le_left]) hNuLe)


set_option maxHeartbeats 800000 in
/-- Helper: for any unretired `r` at `j` and any `w ∈ st.openSet` that does NOT retire `r` at `j + 1`,
    the count of `f ∈ F_pl` having some `i ∈ r.freeOpenSlots` with `f i ∈ geometricBlocked st.placed w`
    is bounded by `m * (C_tot + (M + 2) * 40000 * C_w^M) * (1 / RB2) * vSc0`! -/
private lemma conRes_geomBlocked_card_le
    {n M_dir RB2 R_bdy m_micro D₀ M j : ℕ}
    (hn8 : 8 ≤ n) (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    {C_stk1 C_con : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con)
    (hjN : j ≤ Nat.floor (certMass * (n : ℝ)))
    {pref : Fin (j + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)}
    (hInv : StateInvariant j (pref (Fin.last j)).toProcessState)
    (hDisj : Disjoint (pref (Fin.last j)).openSet (pref (Fin.last j)).placed)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (pref (Fin.last j)))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (pref (Fin.last j)))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (pref (Fin.last j)))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨j, Nat.lt_succ_of_le hjN⟩ pref)
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con j (pref (Fin.last j)))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0))
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hNotRet : ¬ conResRetired r j (pref (Fin.last j)))
    {w : Fin n × Fin n} (hwO : w ∈ (pref (Fin.last j)).openSet)
    (hNotRetIns : match r with
      | .tier0 v z _ => v ∉ insert w (pref (Fin.last j)).placed ∧ z ∉ insert w (pref (Fin.last j)).placed
      | .tier1 L₁ z _ => (insert w (pref (Fin.last j)).placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ insert w (pref (Fin.last j)).placed
      | .tier2 L₁ L₂ _ => (insert w (pref (Fin.last j)).placed ∩ bdyLinePts L₁).card < 2 ∧ (insert w (pref (Fin.last j)).placed ∩ bdyLinePts L₂).card < 2) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let st := pref (Fin.last j)
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    let C_same : ℝ := (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1)
    let C_tot : ℝ := 2000000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ M)
    let F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
      (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
    (((F_pl.filter fun f => ∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed w).card : ℝ)) ≤
      (r.freeOpenSlots.card : ℝ) * (C_tot + ((M + 2 : ℕ) : ℝ) * (40000 * C_w ^ M)) * (1 / (RB2 : ℝ)) *
        conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
  intro p hn st D K_ref C_w C_gbT C_bdy C_same C_tot F_pl
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRet
  have hOpenLive := hRetEx.1; have hBdyLive := hRetEx.2
  have hwNP : w ∉ st.placed := Finset.disjoint_left.mp hDisj hwO
  have hwNotBdy : match r with
      | .tier0 v z _ => w ≠ v ∧ w ≠ z
      | .tier1 L₁ z _ => (∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w ∈ bdyLinePts L₁)) ∧ w ≠ z
      | .tier2 L₁ L₂ _ =>
          (∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₁ ∧ w ∈ bdyLinePts L₁)) ∧
          (∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₂ ∧ w ∈ bdyLinePts L₂)) := by
    have hLine : ∀ L₀ : Band3BdyLineIdx n, (insert w st.placed ∩ bdyLinePts L₀).card < 2 →
        ∀ u ∈ st.placed, ¬ (u ∈ bdyLinePts L₀ ∧ w ∈ bdyLinePts L₀) := fun L₀ hLt u huPl ⟨huL, hwL⟩ => by
      have huw : u ≠ w := fun h => hwNP (h ▸ huPl)
      have hSub : ({u, w} : Finset _) ⊆ insert w st.placed ∩ bdyLinePts L₀ := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem huPl, huL⟩
        · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hwL⟩
      have h2 := Finset.card_le_card hSub; rw [Finset.card_pair huw] at h2; omega
    cases r with
    | tier0 v z T => exact ⟨fun h => hNotRetIns.1 (h ▸ Finset.mem_insert_self _ _), fun h => hNotRetIns.2 (h ▸ Finset.mem_insert_self _ _)⟩
    | tier1 L₁ z T => exact ⟨hLine L₁ hNotRetIns.1, fun h => hNotRetIns.2 (h ▸ Finset.mem_insert_self _ _)⟩
    | tier2 L₁ L₂ T => exact ⟨hLine L₁ hNotRetIns.1, hLine L₂ hNotRetIns.2⟩
  let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun t => r.template.midPlaced t = true
  let d₀ : PaperBand1DirIdx p.R0 := ⟨(1, 0), by
    unfold paperBand1DirFinset
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩⟩, Or.inl ⟨Nat.succ_le_of_lt p.R0_pos, Or.inl rfl⟩⟩⟩
  have hActAll : ∀ f ∈ F_pl, ∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i) := fun f hf i hi => by
    rcases Finset.mem_filter.mp hf with ⟨_, hfPl, hfOp⟩
    unfold IsSlotActiveAt; by_cases hP : ∃ t ∈ P_old, i = midSlot t
    · rw [if_pos hP]; rcases hP with ⟨t, ht, rfl⟩
      exact hfPl (midSlot t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp ht).2⟩)
    · rw [if_neg hP]
      refine hfOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
      unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
      · by_contra hT; push Not at hT
        exact hP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
      · rfl
  have hLiveAll : ∀ i ∈ conFreeSlots r ∅, ¬ (∃ t ∈ P_old, i = midSlot t) →
      paperRefinedCellIsLive p.R0 (band3RegionResCell (r.template.region i)) ∧
      j ≤ paperRefinedCellExitTick n p.R0 (band3RegionResCell (r.template.region i)) := fun i hi hNP => by
    refine hOpenLive i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
    unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
    · by_contra hT; push Not at hT
      exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
    · rfl
  have hPinW : ∀ iStar ∈ r.freeOpenSlots,
      (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar = w).card : ℝ) ≤
      (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := fun iStar hiStar => by
    have hSub : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar = w) ⊆
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          f iStar ∈ latticeLinePts (band1LineOfPtDir d₀ w).dir (band1LineOfPtDir d₀ w).toLatticeIntercept := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfG, hfA, hfW⟩
      exact Finset.mem_filter.mpr ⟨hfG, hfA, hfW ▸ mem_latticeLinePts_band1LineOfPtDir d₀ w⟩
    have hB := card_conBase_band1_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
      hCstk1 hInv hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi r (by cases r <;> exact hBdyLive) P_old iStar
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiStar).2, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨t, ht, rfl⟩; have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiStar).1).2; rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp ht).2] at hF; cases hF)
      hLiveAll (band1LineOfPtDir d₀ w)
    have hSc := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm r
    have hP0 : 0 ≤ (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) := by dsimp [C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
    calc _ ≤ ((40000 * C_w ^ M) * (1 / (RB2 : ℝ))) * (conResGeoFloor r * ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) :=
          le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (by linarith [hB])
      _ ≤ _ := mul_le_mul_of_nonneg_left hSc hP0
  have hSubAll : F_pl.filter (fun f => ∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed w) ⊆
      r.freeOpenSlots.biUnion fun iStar =>
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          f iStar ≠ w ∧ f iStar ∈ geometricBlocked st.placed w ∧ ∀ t : Fin (r.pathLen + 1), f (spineSlot t) ≠ w) ∪
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar = w) ∪
        ((Finset.univ.filter fun t : Fin (r.pathLen + 1) => spineSlot t ∈ r.freeOpenSlots).biUnion fun t =>
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f (spineSlot t) = w) := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfPl, iStar, hiStar, hGB⟩
    have hfG := (Finset.mem_filter.mp hfPl).1
    refine Finset.mem_biUnion.mpr ⟨iStar, hiStar, ?_⟩
    by_cases hEqW : f iStar = w
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG, hActAll f hfPl, hEqW⟩))
    · by_cases hSpW : ∃ t : Fin (r.pathLen + 1), f (spineSlot t) = w
      · rcases hSpW with ⟨t, htW⟩
        have htFree : spineSlot t ∈ r.freeOpenSlots := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold Band3PathTemplateRes.isPlaced; simp [spineSlot]⟩, ?_⟩
          intro hPin
          have hB := (Finset.mem_filter.mp hfG).2.2.1
          cases r with
          | tier0 v z T =>
            simp only [ConResIdx.isPinnedSlot, spineSlot] at hPin
            rcases hPin with h0 | hL
            · have : t = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              subst this; exact hwNotBdy.1 (htW.symm.trans hB.2.1)
            · have : t = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
              subst this; exact hwNotBdy.2 (htW.symm.trans hB.2.2)
          | tier1 L₁ z T =>
            simp only [ConResIdx.isPinnedSlot, spineSlot] at hPin
            have : t = Fin.last (M - 1) := Fin.ext (by simp only [Fin.val_last]; omega)
            subst this; exact hwNotBdy.2 (htW.symm.trans hB.2.2.1)
          | tier2 L₁ L₂ T => exact hPin.elim
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htFree⟩,
          Finset.mem_filter.mpr ⟨hfG, hActAll f hfPl, htW⟩⟩)
      · push Not at hSpW
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, hActAll f hfPl, hEqW, hGB, hSpW⟩))
  have hEachI : ∀ iStar ∈ r.freeOpenSlots,
      ((( ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
            f iStar ≠ w ∧ f iStar ∈ geometricBlocked st.placed w ∧ ∀ t : Fin (r.pathLen + 1), f (spineSlot t) ≠ w) ∪
          ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar = w) ∪
          ((Finset.univ.filter fun t : Fin (r.pathLen + 1) => spineSlot t ∈ r.freeOpenSlots).biUnion fun t =>
            (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
              (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f (spineSlot t) = w)).card : ℝ)) ≤
      (C_tot + ((M + 2 : ℕ) : ℝ) * (40000 * C_w ^ M)) * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := fun iStar hiStar => by
    have hMain := card_conBase_geomBlocked_sameM_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
      hMLo hMHi hCstk1 hCcon hjN hInv hDisj hHS hStk1 hPreExt hNotHaz hConSame hQSlLo hMomMicro hMomBdy hLogRB2
      r (by cases r <;> exact hBdyLive) P_old iStar
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiStar).2, fun _ h => (Finset.notMem_empty _ h).elim⟩)
      (by rintro ⟨t, ht, rfl⟩; have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiStar).1).2; rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp ht).2] at hF; cases hF)
      hLiveAll w hwNP (by cases r <;> exact hwNotBdy)
    have hSc := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm r
    have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
    have hCgbT0 : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hCbdy0 : 0 ≤ C_bdy := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hCsame0 : 0 ≤ C_same := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
      (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
    have hCtot0 : 0 ≤ C_tot := mul_nonneg (by norm_num)
      (add_nonneg hCsame0 (mul_nonneg (add_nonneg (add_nonneg hCbdy0 hCgbT0) zero_le_one) (pow_nonneg hCw0 _)))
    have hM1 : (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
          f iStar ≠ w ∧ f iStar ∈ geometricBlocked st.placed w ∧ ∀ t : Fin (r.pathLen + 1), f (spineSlot t) ≠ w).card : ℝ) ≤
        C_tot * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j :=
      le_trans (by linarith [hMain]) (mul_le_mul_of_nonneg_left hSc (by positivity))
    have hM2 := hPinW iStar hiStar
    have hM3 : ((( (Finset.univ.filter fun t : Fin (r.pathLen + 1) => spineSlot t ∈ r.freeOpenSlots).biUnion fun t =>
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f (spineSlot t) = w).card : ℝ)) ≤
        ((M + 1 : ℕ) : ℝ) * (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
      have hCardT : ((Finset.univ.filter fun t : Fin (r.pathLen + 1) => spineSlot t ∈ r.freeOpenSlots).card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
        have hPL : r.pathLen ≤ M := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
        exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; (try dsimp [K_op, p] at *); omega)
      calc _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (r.pathLen + 1) => spineSlot t ∈ r.freeOpenSlots),
              ((40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) :=
            le_trans (by exact_mod_cast Finset.card_biUnion_le) (Finset.sum_le_sum fun t ht => hPinW (spineSlot t) (Finset.mem_filter.mp ht).2)
        _ = ((Finset.univ.filter fun t : Fin (r.pathLen + 1) => spineSlot t ∈ r.freeOpenSlots).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have h0 : 0 ≤ (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j := by
              dsimp [C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); have := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j; positivity
            have := mul_le_mul_of_nonneg_right hCardT h0; linarith
    have hU : (((((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
            f iStar ≠ w ∧ f iStar ∈ geometricBlocked st.placed w ∧ ∀ t : Fin (r.pathLen + 1), f (spineSlot t) ≠ w) ∪
          ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar = w) ∪
          ((Finset.univ.filter fun t : Fin (r.pathLen + 1) => spineSlot t ∈ r.freeOpenSlots).biUnion fun t =>
            (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
              (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f (spineSlot t) = w)).card : ℝ)) ≤
        (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧
            f iStar ≠ w ∧ f iStar ∈ geometricBlocked st.placed w ∧ ∀ t : Fin (r.pathLen + 1), f (spineSlot t) ≠ w).card : ℝ) +
        (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar = w).card : ℝ) +
        ((( (Finset.univ.filter fun t : Fin (r.pathLen + 1) => spineSlot t ∈ r.freeOpenSlots).biUnion fun t =>
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f (spineSlot t) = w).card : ℝ)) := by
      exact_mod_cast le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hM2Eq : ((M + 2 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hM2Eq]; linarith
  calc (((F_pl.filter fun f => ∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed w).card : ℝ))
      ≤ ∑ _iStar ∈ r.freeOpenSlots, ((C_tot + ((M + 2 : ℕ) : ℝ) * (40000 * C_w ^ M)) * (1 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r j) :=
        le_trans (by exact_mod_cast le_trans (Finset.card_le_card hSubAll) Finset.card_biUnion_le) (Finset.sum_le_sum hEachI)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 2400000 in
/-- **DETERMINISTIC JUMP CAP ON GOOD STEPS (`conResPostZProc_jump_cap_on_good`)**:
    For ALL `k' ≤ j < N` (`k_act ≤ k'`), on any positive-probability trajectory `ω` with
    `¬ conBadBand1Lines j hj ω ∧ ¬ conBadThinStep ... r j hj ω`,
    `Z(j + 1, ω) - Z(j, ω) ≤ C_J * ((ln n)^2 / RB2) * conResVScale r k'`! -/
theorem conResPostZProc_jump_cap_on_good (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ M k' j : ℕ}
    (hn8 : 8 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hLogSm : (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4)
    (hK1Sm : conK1Post q * (certScheduleBaseActual.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hK2Sm : (certScheduleBaseActual.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (sgn : Bool) (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hkActLe : conResKAct (N := Nat.floor (certMass * (n : ℝ))) q r ≤ k')
    (hk'j : k' ≤ j) (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_con P_thin_max : ℝ} (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con) (hPthinNN : 0 ≤ P_thin_max)
    (hThinRB2 : P_thin_max ≤ 1 / (RB2 : ℝ))
    (hLogNRB2 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (RB2 : ℝ))
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hGoodB1 : ¬ conBadBand1Lines j hj ω)
    (hGoodThin : ¬ conBadThinStep (RB2 := RB2) (R_bdy := R_bdy) (by omega : 0 < n) hm C_stk1 C_con P_thin_max r j hj ω) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let K_op : ℕ := 2 * p.Mstk + 1
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    let C_same : ℝ := (2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_tot : ℝ := 2000000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ p.Mstk)
    let C_pin : ℝ := max ((2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
    let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
    let C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + C_deltaQ)
    let C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
      ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
      ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
      (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
    let C_det : ℝ := (2 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W
    let C_J : ℝ := (p.Mstk : ℝ) * C_pin +
      ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * (K_op : ℝ) * (40000 * C_w ^ p.Mstk) +
      (K_op : ℝ) * (C_tot + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk)) +
      2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_con) + ((K_op : ℝ) + 1) * (40000 * C_w ^ p.Mstk) + C_det
    let Z := fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn
    liftPrefixProc Z () (j + 1) ω - liftPrefixProc Z () j ω ≤
      C_J * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * conResVScale hn M_dir RB2 R_bdy hm D₀ r k' := by
  intro p hn D K_ref K_op C_w C_gbT C_bdy C_same C_tot C_pin C_deltaQ C_lip_ref C_lip_W C_det C_J Z
  let N := Nat.floor (certMass * (n : ℝ))
  let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set st' := ω ⟨j + 1, Nat.succ_lt_succ hj⟩
  set vSc0 := conResVScale hn M_dir RB2 R_bdy hm D₀ r j
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hLogSq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hCJ0 : 0 ≤ C_J := by
    dsimp [C_J, C_pin, C_tot, C_same, C_bdy, C_gbT, C_w, C_det, C_lip_ref, C_lip_W, C_deltaQ]
    unfold certAlphaDiscStepLip
    have := p.C0_pos; have := p.eta1_pos; have := p.Cdir_pos; have := p.c0_pos; have := p.huMax_ge1
    have := conPsiEff_ge_two; have := conK1Post_pos q; have := conK2Post_pos q; have := conBeta0Inv_pos; positivity
  have hVS0 := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j
  have hAnti := conResVScale_anti (RB2 := RB2) (R_bdy := R_bdy) (by omega) hm r hk'j
  have hZId := (conResPostZProc_identities q hn M_dir RB2 R_bdy hm D₀ r sgn).2.2 j hj ω (le_trans hkActLe hk'j)
  rw [hZId]
  split_ifs with hRun
  swap
  · exact mul_nonneg (mul_nonneg hCJ0 (by positivity)) (conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r k').le
  -- Both `¬ conResRetired r j st` AND `¬ conResRetired r (j + 1) st'` hold!
  have hNotRetJ : ¬ conResRetired r j st :=
    not_rule_of_lt_prefixStop (conResFullRetireRule (N := N) r) ω hRun.2 ⟨j, Nat.lt_succ_of_le hj.le⟩ (Nat.le_succ j)
  have hNotRetJ1 : ¬ conResRetired r (j + 1) st' :=
    not_rule_of_lt_prefixStop (conResFullRetireRule (N := N) r) ω hRun.2 ⟨j + 1, Nat.succ_lt_succ hj⟩ le_rfl
  -- Extract the exact step coins `(w, v, t)` with `w ∈ st.openSet` and `st' = stepFromCoins spec.linePts st w v t`!
  have hStepPos : 0 < fullThreeBandTrans spec j st st' := by
    by_contra hLe
    have h0 : fullThreeBandTrans spec j st st' = 0 := le_antisymm (not_lt.mp hLe) ((fullThreeBandKernel spec).nonneg j _ _)
    have hP0 : (∏ i : Fin N, fullThreeBandTrans spec i.1 (ω i.castSucc) (ω i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin N)) h0
    have hProb0 : (markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N).prob ω = 0 := by
      unfold markovPathSpace pathWeight fullThreeBandKernel; dsimp only; rw [hP0, mul_zero]
    linarith
  have hExStep : ∃ w ∈ st.openSet, ∃ v t, st' = stepFromCoins spec.linePts st w v t := by
    by_contra hNo; push Not at hNo
    have hZero : fullThreeBandTrans spec j st st' = 0 := by
      unfold fullThreeBandTrans; rw [if_neg (by rw [hNotAb]; decide)]
      refine Finset.sum_eq_zero fun c hc => mul_eq_zero_of_right _ ?_
      have hNEc : (st.openSet ∩ spec.cellPts c).card ≠ 0 := hNonempty c hc
      dsimp only; rw [if_neg hNEc]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun v _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ (if_neg (hNo w (Finset.mem_inter.mp hw).1 v t))))
    linarith
  rcases hExStep with ⟨w, hwO, v, t, hSt'Eq⟩
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRetJ
  have hOpenLive := hRetEx.1; have hBdyLive := hRetEx.2
  have hNotRetIns : match r with
      | .tier0 v0 z _ => v0 ∉ insert w st.placed ∧ z ∉ insert w st.placed
      | .tier1 L₁ z _ => (insert w st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ insert w st.placed
      | .tier2 L₁ L₂ _ => (insert w st.placed ∩ bdyLinePts L₁).card < 2 ∧ (insert w st.placed ∩ bdyLinePts L₂).card < 2 := by
    have hPlEq : st'.placed = insert w st.placed := by rw [hSt'Eq]; rfl
    have hB := (conRes_bdyLive_of_not_retired r (j + 1) st' hNotRetJ1).2
    cases r <;> simpa [hPlEq] using hB
  -- Bound `|V_r(st') - V_r(st)|` by decomposing changed realizations into 4 observable pieces!
  let F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
  let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun u => r.template.midPlaced u = true
  let chgLines := Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => st'.lineState l ≠ st.lineState l
  let F_cre (j_mid : Fin r.pathLen) := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r {j_mid}, IsSlotActiveAt st P_old i (f i)) ∧ f (midSlot j_mid) = w
  let F_b1 (l : PaperBand1LineIdx n p.R0) := F_pl.filter fun f =>
    ∃ i ∈ r.freeOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept
  let F_gb := F_pl.filter fun f => ∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed w
  let F_thin (u : Fin n × Fin n) := F_pl.filter fun f => ∃ i ∈ r.freeOpenSlots, f i = u
  have hDiffSub : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f =>
        (if IsBand3StateValidRes r.template r.isPinnedSlot st' f then (1 : ℝ) else 0) ≠
        (if IsBand3StateValidRes r.template r.isPinnedSlot st f then (1 : ℝ) else 0)) ⊆
      P_old.biUnion F_cre ∪ chgLines.biUnion F_b1 ∪ F_gb ∪ (obsThinnedSites st st').biUnion F_thin := by
    intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hNe⟩
    have hInj := (Finset.mem_filter.mp hfG).2.1
    by_cases hInPl : f ∈ F_pl
    · -- `f ∈ F_pl`: if `f` changes validity, some `i ∈ r.freeOpenSlots` either leaves `openSet` or changes Band-1 signature!
      have hAllOp := (Finset.mem_filter.mp hInPl).2.2
      have hSomeChg : (∃ i ∈ r.freeOpenSlots, f i ∉ st'.openSet) ∨
          ∃ i ∈ r.freeOpenSlots, ∃ d : PaperBand1DirIdx p.R0, st'.lineState (band1LineOfPtDir d (f i)) ≠ st.lineState (band1LineOfPtDir d (f i)) := by
        by_contra hNone; push Not at hNone
        apply hNe; refine if_congr ?_ rfl rfl; constructor
        · intro hV'; refine ⟨fun i _ hPl => (Finset.mem_filter.mp hInPl).2.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩), fun i hNP hOp => ?_⟩
          have hiM : i ∈ r.freeOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hNP⟩
          refine ⟨hAllOp i hiM, funext fun d => ?_⟩
          have hS := congrFun (hV'.2 i hNP hOp).2 d
          unfold siteStateSig at hS ⊢; rwa [hNone.2 i hiM d] at hS
        · intro hV; refine ⟨fun i hNP hPl => by rw [hSt'Eq]; exact Finset.mem_insert_of_mem (hV.1 i hNP hPl), fun i hNP hOp => ?_⟩
          have hiM : i ∈ r.freeOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hNP⟩
          refine ⟨hNone.1 i hiM, funext fun d => ?_⟩
          have hS := congrFun (hV.2 i hNP hOp).2 d
          unfold siteStateSig at hS ⊢; rwa [hNone.2 i hiM d]
      rcases hSomeChg with ⟨i, hi, hiOut⟩ | ⟨i, hi, d, hdNe⟩
      · by_cases hGB : f i ∈ geometricBlocked st.placed w
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hInPl, i, hi, hGB⟩))
        · by_cases hL : ∃ d : PaperBand1DirIdx p.R0, st'.lineState (band1LineOfPtDir d (f i)) ≠ st.lineState (band1LineOfPtDir d (f i))
          · rcases hL with ⟨d, hd⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d (f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
                Finset.mem_filter.mpr ⟨hInPl, i, hi, mem_latticeLinePts_band1LineOfPtDir d (f i)⟩⟩)))
          · push Not at hL
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f i, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hAllOp i hi, hiOut⟩, fun w' hw' => ?_, hL⟩, Finset.mem_filter.mpr ⟨hInPl, i, hi, rfl⟩⟩)
            have hw'Eq : w' = w := by
              rcases Finset.mem_sdiff.mp hw' with ⟨hIn, hNot⟩
              rw [hSt'Eq] at hIn; exact (Finset.mem_insert.mp hIn).resolve_right hNot
            rwa [hw'Eq]
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d (f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdNe⟩,
            Finset.mem_filter.mpr ⟨hInPl, i, hi, mem_latticeLinePts_band1LineOfPtDir d (f i)⟩⟩)))
    · -- `f ∉ F_pl`: must become valid at `st'`, so `f ∈ P_old.biUnion F_cre`!
      have hSt0 : ¬ IsBand3StateValidRes r.template r.isPinnedSlot st f := fun hV => hInPl
        (Finset.mem_filter.mpr ⟨hfG, fun i hi => hV.1 i (r.not_isPinnedSlot_of_mem_placedSlots hi) (Finset.mem_filter.mp hi).2,
          fun i hi => (hV.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1⟩)
      have hVal' : IsBand3StateValidRes r.template r.isPinnedSlot st' f := by
        by_contra hN; rw [if_neg hN, if_neg hSt0] at hNe; exact hNe rfl
      have hAllOp : ∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet := fun i hi => by
        rw [hSt'Eq] at hVal'
        exact stepFromCoins_openSet_subset spec.linePts st w v t
          (hVal'.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
      have hNotAllPl : ¬ ∀ i ∈ r.template.placedSlots, f i ∈ st.placed := fun hPl => hInPl (Finset.mem_filter.mpr ⟨hfG, hPl, hAllOp⟩)
      push Not at hNotAllPl; rcases hNotAllPl with ⟨i₀, hi₀Pl, hi₀Not⟩
      have hN := hVal'.1 i₀ (r.not_isPinnedSlot_of_mem_placedSlots hi₀Pl) (Finset.mem_filter.mp hi₀Pl).2
      rw [hSt'Eq] at hN; have hfi₀W : f i₀ = w := (Finset.mem_insert.mp hN).resolve_right hi₀Not
      have hi₀Odd : i₀.1 % 2 = 1 := by
        have hP := (Finset.mem_filter.mp hi₀Pl).2; unfold Band3PathTemplateRes.isPlaced at hP; split_ifs at hP with hO; exact hO
      let j_mid : Fin r.pathLen := ⟨i₀.1 / 2, by have := i₀.2; omega⟩
      have hi₀Mid : i₀ = midSlot j_mid := Fin.ext (by dsimp [midSlot, j_mid]; omega)
      have hjM : j_mid ∈ P_old := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hP := (Finset.mem_filter.mp hi₀Pl).2; rwa [hi₀Mid, Band3PathTemplateRes.isPlaced_midSlot] at hP⟩
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j_mid, hjM, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hi₀Mid ▸ hfi₀W⟩⟩)))
      unfold IsSlotActiveAt; by_cases hPl : ∃ t' ∈ P_old, i = midSlot t'
      · rw [if_pos hPl]; rcases hPl with ⟨t', ht', rfl⟩
        have htNe : midSlot t' ≠ i₀ := fun h => (Finset.mem_filter.mp hi).2.2 j_mid (Finset.mem_singleton_self _) (h.trans hi₀Mid)
        have htPl : midSlot t' ∈ r.template.placedSlots := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp ht').2⟩
        have hNt := hVal'.1 (midSlot t') (r.not_isPinnedSlot_of_mem_placedSlots htPl) (Finset.mem_filter.mp htPl).2
        rw [hSt'Eq] at hNt; exact (Finset.mem_insert.mp hNt).resolve_left fun hEq => htNe (hInj (hEq.trans hfi₀W.symm))
      · rw [if_neg hPl]
        refine hAllOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
        unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
        · by_contra hT; push Not at hT
          exact hPl ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        · rfl
  -- Bound each of the 4 pieces!
  have hDiffBound : |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st' - conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st| ≤
      (((P_old.biUnion F_cre).card : ℝ) + ((chgLines.biUnion F_b1).card : ℝ) + (F_gb.card : ℝ) +
        ∑ u ∈ obsThinnedSites st st', ((F_thin u).card : ℝ)) := by
    unfold conResRawCount band3PathCountRes
    rw [← Finset.sum_sub_distrib]
    calc |∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, _|
        ≤ ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f =>
            (if IsBand3StateValidRes r.template r.isPinnedSlot st' f then (1 : ℝ) else 0) ≠
            (if IsBand3StateValidRes r.template r.isPinnedSlot st f then (1 : ℝ) else 0))).card : ℝ) := by
          have hC : (∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r,
                if (if IsBand3StateValidRes r.template r.isPinnedSlot st' f then (1 : ℝ) else 0) ≠
                   (if IsBand3StateValidRes r.template r.isPinnedSlot st f then (1 : ℝ) else 0) then (1 : ℝ) else 0) =
              (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f =>
                (if IsBand3StateValidRes r.template r.isPinnedSlot st' f then (1 : ℝ) else 0) ≠
                (if IsBand3StateValidRes r.template r.isPinnedSlot st f then (1 : ℝ) else 0))).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [← hC]
          refine Finset.sum_le_sum fun f _ => ?_
          by_cases h1 : IsBand3StateValidRes r.template r.isPinnedSlot st' f <;>
            by_cases h2 : IsBand3StateValidRes r.template r.isPinnedSlot st f <;> simp [h1, h2]
      _ ≤ _ := by
          have h1 := Finset.card_le_card hDiffSub
          have h2 := le_trans h1 (Finset.card_union_le _ _)
          have h3 := le_trans h2 (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          have h4 := le_trans h3 (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
          have h5 := le_trans h4 (Nat.add_le_add_left Finset.card_biUnion_le _)
          exact_mod_cast h5
  -- Piece 1: `P_old.biUnion F_cre ≤ M * C_pin * (1 / RB2) * vSc0`!
  have hP1 : ((P_old.biUnion F_cre).card : ℝ) ≤ (p.Mstk : ℝ) * C_pin * (1 / (RB2 : ℝ)) * vSc0 := by
    have hEach : ∀ j_mid ∈ P_old, ((F_cre j_mid).card : ℝ) ≤ C_pin * (1 / (RB2 : ℝ)) * vSc0 := fun j_mid hjM => by
      have hPin := card_conBase_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
        hCstk1 hCcon hInvSt hDisj hHS hStk1 hPreExt hConSame hQSlLo hMomMicro hMomBdy hMLo hMHi r (by cases r <;> exact hBdyLive)
        P_old ({j_mid} : Finset _) (Finset.singleton_nonempty j_mid)
        (fun i hi hNP => by
          refine hOpenLive i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
          unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
          · by_contra hT; push Not at hT
            exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rfl) (fun _ => w)
      simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at hPin
      have hMidFree : midSlot j_mid ∈ conFreeSlots r ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        r.not_isPinnedSlot_of_mem_placedSlots (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩),
        fun _ h => (Finset.notMem_empty _ h).elim⟩
      have hSetEq : conFreeSlots r ∅ = insert (midSlot j_mid) (conFreeSlots r {j_mid}) := by
        ext i; simp only [conFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, false_implies, implies_true, and_true, Finset.mem_insert, Finset.mem_singleton, forall_eq]
        by_cases hEq : i = midSlot j_mid
        · subst hEq; simp [(Finset.mem_filter.mp hMidFree).2.1]
        · simp [hEq]
      have hNotIn : midSlot j_mid ∉ conFreeSlots r {j_mid} := fun h => (Finset.mem_filter.mp h).2.2 j_mid (Finset.mem_singleton_self _) rfl
      have hProdEq : (conResGeoFloor r / (n : ℝ)) * ∏ i ∈ conFreeSlots r {j_mid}, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i =
          conResGeoFloor r * ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i := by
        rw [hSetEq, Finset.prod_insert hNotIn]; unfold slotWtAt; rw [if_pos ⟨j_mid, hjM, rfl⟩]; ring
      have hSc := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm r
      have hCpLe : max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * C_w ^ M) ≤ C_pin := max_le_max
        (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))) hCcon)
          (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) hMHi]) (by positivity) (by positivity)) (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi) (by norm_num))
      have hCp0 : 0 ≤ C_pin := le_trans (by dsimp [C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity) (le_max_right _ _)
      calc ((F_cre j_mid).card : ℝ)
          ≤ max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) *
              ((conResGeoFloor r / (n : ℝ)) * ∏ i ∈ conFreeSlots r {j_mid}, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) := by linarith [hPin]
        _ ≤ C_pin * (1 / (RB2 : ℝ)) * vSc0 := by
            rw [hProdEq]; exact mul_le_mul (mul_le_mul_of_nonneg_right hCpLe (by positivity)) hSc
              (mul_nonneg (conResGeoFloor_pos (by omega) r).le (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)) (by positivity)
    have hPoldLe : (P_old.card : ℝ) ≤ (p.Mstk : ℝ) := by
      have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
      exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact hPL)
    calc ((P_old.biUnion F_cre).card : ℝ) ≤ ∑ _j ∈ P_old, (C_pin * (1 / (RB2 : ℝ)) * vSc0) :=
          le_trans (by exact_mod_cast Finset.card_biUnion_le) (Finset.sum_le_sum hEach)
      _ = (P_old.card : ℝ) * (C_pin * (1 / (RB2 : ℝ)) * vSc0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have h0 : 0 ≤ C_pin * (1 / (RB2 : ℝ)) * vSc0 := by dsimp [C_pin, C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
          have := mul_le_mul_of_nonneg_right hPoldLe h0; linarith
  -- Piece 2: `chgLines.biUnion F_b1` bounded via `hGoodB1` + `card_conBase_band1_pin_le`!
  have hP2 : ((chgLines.biUnion F_b1).card : ℝ) ≤
      ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * (K_op : ℝ) * (40000 * C_w ^ p.Mstk) *
        ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * vSc0 := by
    have hChgLe : (chgLines.card : ℝ) ≤ ((D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + 1) * (Real.log (n : ℝ)) ^ 2 := by
      have hG : (chgLines.card : ℝ) ≤ (D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) + (Real.log (n : ℝ)) ^ 2 := not_lt.mp hGoodB1
      have h0 : 0 ≤ (D : ℝ) + 2 * ((D : ℝ) * (4 * (p.R0 : ℝ) + 1) * p.Cdir) := by have := p.Cdir_pos; positivity
      nlinarith
    have hEachL : ∀ l : PaperBand1LineIdx n p.R0, ((F_b1 l).card : ℝ) ≤ (K_op : ℝ) * (40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0 := fun l => by
      have hSub : F_b1 l ⊆ r.freeOpenSlots.biUnion fun iStar =>
          (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept := fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfPl, iStar, hiStar, hfL⟩
        rcases Finset.mem_filter.mp hfPl with ⟨hfG, hfPlA, hfOpA⟩
        refine Finset.mem_biUnion.mpr ⟨iStar, hiStar, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hfL⟩⟩
        unfold IsSlotActiveAt; by_cases hP : ∃ u ∈ P_old, i = midSlot u
        · rw [if_pos hP]; rcases hP with ⟨u, hu, rfl⟩
          exact hfPlA (midSlot u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hu).2⟩)
        · rw [if_neg hP]
          refine hfOpA i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
          unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
          · by_contra hT; push Not at hT
            exact hP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rfl
      have hOpLe : (r.freeOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by
        have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
        exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; (try dsimp [K_op, p] at *); omega)
      have hCwM : C_w ^ M ≤ C_w ^ p.Mstk := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi
      have hEachI : ∀ iStar ∈ r.freeOpenSlots,
          (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
              (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
          (40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0 := fun iStar hiStar => by
        have hB := card_conBase_band1_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
          hCstk1 hInvSt hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi r (by cases r <;> exact hBdyLive) P_old iStar
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiStar).2, fun _ h => (Finset.notMem_empty _ h).elim⟩)
          (by rintro ⟨u, hu, rfl⟩; have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiStar).1).2; rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hu).2] at hF; cases hF)
          (fun i hi hNP => by
            refine hOpenLive i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
            unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
            · by_contra hT; push Not at hT
              exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            · rfl) l
        have hSc := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm r
        have h0 : 0 ≤ (40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) := by dsimp [C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
        calc _ ≤ ((40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) * (conResGeoFloor r * ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) :=
              le_trans (by linarith [hB]) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwM (by norm_num)) (by positivity))
                (mul_nonneg (conResGeoFloor_pos (by omega) r).le (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
          _ ≤ _ := mul_le_mul_of_nonneg_left hSc h0
      calc ((F_b1 l).card : ℝ) ≤ ∑ _i ∈ r.freeOpenSlots, ((40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0) :=
            le_trans (by exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le) (Finset.sum_le_sum hEachI)
        _ = (r.freeOpenSlots.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have h0 : 0 ≤ (40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0 := by dsimp [C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
            have := mul_le_mul_of_nonneg_right hOpLe h0; linarith
    calc ((chgLines.biUnion F_b1).card : ℝ) ≤ ∑ _l ∈ chgLines, ((K_op : ℝ) * (40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0) :=
          le_trans (by exact_mod_cast Finset.card_biUnion_le) (Finset.sum_le_sum fun l _ => hEachL l)
      _ = (chgLines.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have h0 : 0 ≤ (K_op : ℝ) * (40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0 := by dsimp [C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity
          refine le_trans (mul_le_mul_of_nonneg_right hChgLe h0) (le_of_eq (by ring))
  -- Piece 3: `F_gb.card` bounded via `conRes_geomBlocked_card_le`!
  have hP3 : (F_gb.card : ℝ) ≤ (K_op : ℝ) * (C_tot + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk)) * (1 / (RB2 : ℝ)) * vSc0 := by
    have hGB := conRes_geomBlocked_card_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
      hMLo hMHi hCstk1 hCcon hj.le (pref := pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
      hInvSt hDisj hHS hStk1 hPreExt hNotHaz hConSame hQSlLo hMomMicro hMomBdy hLogRB2 r hNotRetJ hwO (by cases r <;> exact hNotRetIns)
    have hOpLe : (r.freeOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by
      have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
      exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; (try dsimp [K_op, p] at *); omega)
    have hCwM : C_w ^ M ≤ C_w ^ p.Mstk := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi
    have hSameLe : (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) ≤ C_same :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))) hCcon)
        (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) hMHi]) (by positivity) (by positivity)
    have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
    have hCgbT0 : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hCbdy0 : 0 ≤ C_bdy := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hBdyGb1 : 0 ≤ C_bdy + C_gbT + 1 := add_nonneg (add_nonneg hCbdy0 hCgbT0) zero_le_one
    have hTotLe : 2000000 * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) + (C_bdy + C_gbT + 1) * C_w ^ M) ≤ C_tot :=
      mul_le_mul_of_nonneg_left (add_le_add hSameLe (mul_le_mul_of_nonneg_left hCwM hBdyGb1)) (by norm_num)
    have hM2Le : ((M + 2 : ℕ) : ℝ) * (40000 * C_w ^ M) ≤ ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk) :=
      mul_le_mul (by exact_mod_cast Nat.add_le_add_right hMHi 2) (mul_le_mul_of_nonneg_left hCwM (by norm_num))
        (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)) (Nat.cast_nonneg _)
    have hRHS0 : 0 ≤ 2000000 * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) + (C_bdy + C_gbT + 1) * C_w ^ M) +
        ((M + 2 : ℕ) : ℝ) * (40000 * C_w ^ M) :=
      add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
        (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one))
        (mul_nonneg hBdyGb1 (pow_nonneg hCw0 _)))) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)))
    refine le_trans hGB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hOpLe (add_le_add hTotLe hM2Le)
      hRHS0 (Nat.cast_nonneg _)) (by positivity)) hVS0.le)
  -- Piece 4: `∑ u ∈ obsThinnedSites, (F_thin u).card` bounded directly by `hGoodThin`!
  have hP4 : (∑ u ∈ obsThinnedSites st st', ((F_thin u).card : ℝ)) ≤
      (2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_con) + ((K_op : ℝ) + 1) * (40000 * C_w ^ p.Mstk)) *
        ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * vSc0 := by
    have hGT : (∑ u ∈ obsThinnedSites st st', ((F_thin u).card : ℝ)) ≤
        2 * ((r.freeOpenSlots.card : ℝ) * P_thin_max * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0)) +
        (((r.freeOpenSlots.card : ℝ) + 1) * (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * vSc0) * (Real.log (n : ℝ)) ^ 2 :=
      not_lt.mp hGoodThin
    have hOpLe : (r.freeOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by
      have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
      exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; (try dsimp [K_op, p] at *); omega)
    have hPowLe : (2 : ℝ) ^ (D * (2 * M + 1)) ≤ (2 : ℝ) ^ (D * K_op) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))
    have hCwM : C_w ^ M ≤ C_w ^ p.Mstk := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi
    have hT1 : 2 * ((r.freeOpenSlots.card : ℝ) * P_thin_max * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * vSc0)) ≤
        2 * (K_op : ℝ) * ((2 : ℝ) ^ (D * K_op) * C_con) * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * vSc0 := by
      have hPR : P_thin_max ≤ (Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ) :=
        le_trans hThinRB2 (div_le_div_of_nonneg_right hLogSq1 (Nat.cast_nonneg RB2))
      have h1 := mul_le_mul hOpLe hPR hPthinNN (by positivity)
      have h2 := mul_le_mul h1 (mul_le_mul_of_nonneg_right hPowLe hCcon) (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)) hVS0.le
      linarith
    have hT2 : (((r.freeOpenSlots.card : ℝ) + 1) * (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) * vSc0) * (Real.log (n : ℝ)) ^ 2 ≤
        ((K_op : ℝ) + 1) * (40000 * C_w ^ p.Mstk) * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * vSc0 := by
      have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
      have h1 := mul_le_mul (by linarith : (r.freeOpenSlots.card : ℝ) + 1 ≤ (K_op : ℝ) + 1)
        (mul_le_mul_of_nonneg_left hCwM (by norm_num : (0 : ℝ) ≤ 40000))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40000) (pow_nonneg hCw0 _))
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (div_nonneg (sq_nonneg (Real.log (n : ℝ))) (Nat.cast_nonneg RB2)) hVS0.le)
      refine le_trans (le_of_eq (by ring)) (le_trans h2 (le_of_eq (by ring)))
    linarith
  -- Piece 5: deterministic `|ΔvRef| + |ΔB_exact|` via `conResVRef_and_barrier_oneStep_lip`!
  have hDet := conResVRef_and_barrier_oneStep_lip (RB2 := RB2) (R_bdy := R_bdy) q hQD hn8 hM hDiv80k hMSize hnSize hLogSm hK1Sm hK2Sm hm hMHi hj r
  have hDetLe : |conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVRef hn M_dir RB2 R_bdy hm D₀ r j| +
      |conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j| ≤
      C_det * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * vSc0 := by
    have hRate : Real.log (n : ℝ) / (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ) :=
      le_trans hLogNRB2 (div_le_div_of_nonneg_right hLogSq1 (Nat.cast_nonneg RB2))
    have hCdet0 : 0 ≤ C_det := by
      dsimp [C_det, C_lip_ref, C_lip_W, C_deltaQ]; unfold certAlphaDiscStepLip
      have := p.c0_pos; have := p.huMax_ge1; have := conPsiEff_ge_two; have := conBeta0Inv_pos; have := conK1Post_pos q; have := conK2Post_pos q; positivity
    exact le_trans hDet (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRate hCdet0) hVS0.le)
  -- Combine `|ΔG_j| ≤ |ΔV_r| + |ΔvRef| + |ΔB_exact|` and replace `vSc0 ≤ vSc(k')`!
  have hDeltaG : conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn (j + 1) st' - conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j st ≤
      |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st' - conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st| +
      |conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVRef hn M_dir RB2 R_bdy hm D₀ r j| +
      |conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j| := by
    unfold conResPostRawG
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linarith [neg_le_abs (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st' - conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st),
                le_abs_self (conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVRef hn M_dir RB2 R_bdy hm D₀ r j),
                neg_le_abs (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j)]
    · linarith [le_abs_self (conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st' - conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st),
                neg_le_abs (conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVRef hn M_dir RB2 R_bdy hm D₀ r j),
                neg_le_abs (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j)]
  have h1LeSq : 1 / (RB2 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ) := div_le_div_of_nonneg_right hLogSq1 (Nat.cast_nonneg RB2)
  have hP1' : ((P_old.biUnion F_cre).card : ℝ) ≤ (p.Mstk : ℝ) * C_pin * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * vSc0 :=
    le_trans hP1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1LeSq (by dsimp [C_pin, C_w]; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity)) hVS0.le)
  have hP3' : (F_gb.card : ℝ) ≤ (K_op : ℝ) * (C_tot + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk)) * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * vSc0 :=
    le_trans hP3 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1LeSq (by dsimp [C_tot, C_same, C_bdy, C_gbT, C_w]; have := p.C0_pos; have := p.eta1_pos; have : (0 : ℝ) ≤ max 64 C_stk1 := le_trans (by norm_num) (le_max_left _ _); positivity)) hVS0.le)
  have hAtJ : conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn (j + 1) st' - conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j st ≤
      C_J * ((Real.log (n : ℝ)) ^ 2 / (RB2 : ℝ)) * vSc0 := by
    dsimp only [C_J]; linarith
  exact le_trans hAtJ (mul_le_mul_of_nonneg_left hAnti (mul_nonneg hCJ0 (by positivity)))

private lemma conResPostRawG_abs_diff_le (q : certScheduleBaseActual.DEMParams)
    {n M_dir RB2 R_bdy m_micro D₀ M : ℕ} (hn : 0 < n) (hm : 0 < m_micro)
    (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M) (sgn : Bool) (j : ℕ)
    (next st : FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0)) :
    |conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn (j + 1) next -
     conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j st| ≤
    |conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r next -
     conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st| +
    |conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVRef hn M_dir RB2 R_bdy hm D₀ r j| +
    |conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) -
     conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j| := by
  have hAux1 : ∀ a b c : ℝ, |(-a + b) - c| ≤ |a| + |b| + |c| := fun a b c => by
    have h1 := abs_sub (-a + b) c
    have h2 := abs_add_le (-a) b
    rw [abs_neg] at h2; linarith
  have hAux2 : ∀ a b c : ℝ, |(a - b) - c| ≤ |a| + |b| + |c| := fun a b c => by
    have h1 := abs_sub (a - b) c
    have h2 := abs_sub a b; linarith
  unfold conResPostRawG
  cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hEq : -(conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r next - conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1)) -
        conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) -
        (-(conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st - conResVRef hn M_dir RB2 R_bdy hm D₀ r j) -
        conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j) =
        (-(conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r next - conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st) +
         (conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVRef hn M_dir RB2 R_bdy hm D₀ r j)) -
        (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j) := by ring
    rw [hEq]; exact hAux1 _ _ _
  · have hEq : (conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r next - conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1)) -
        conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) -
        ((conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st - conResVRef hn M_dir RB2 R_bdy hm D₀ r j) -
        conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j) =
        ((conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r next - conResRawCount hn certScheduleBaseActual.R0 M_dir RB2 R_bdy hm D₀ r st) -
         (conResVRef hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResVRef hn M_dir RB2 R_bdy hm D₀ r j)) -
        (conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r (j + 1) - conResBarrierExact q hn M_dir RB2 R_bdy hm D₀ r j) := by ring
    rw [hEq]; exact hAux2 _ _ _

set_option maxHeartbeats 3200000 in
/-- **ONE-STEP CONDITIONAL QUADRATIC VARIATION BOUND (`conResPostZProc_quadVar_step_le`)**:
    For ALL `k' ≤ j < N` (`k_act ≤ k'`), on any good positive-probability path `ω`,
    `E[(Z(j + 1) - Z(j))² | ℱ_j](ω) ≤ C_Q * (ln n / (n * RB2)) * (conResVScale r k')²`! -/
theorem conResPostZProc_quadVar_step_le (q : certScheduleBaseActual.DEMParams)
    (hQD : Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0) ≤ q.D)
    {n M_dir RB2 R_bdy m_micro D₀ M k' j : ℕ}
    (hn8 : 8 ≤ n) (hM : 0 < M_dir) (hDiv80k : 80000 ∣ M_dir)
    (hMSize : 2 * certBandOscConst ≤ certEpsDir * (M_dir : ℝ))
    (hnSize : (10594 : ℝ) * certMaxStageRate ≤ (3 / 100 : ℝ) * certEpsDir * (n : ℝ))
    (hLogSm : (conPsiEff + certAlphaDiscStepLip + 1) * Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4)
    (hK1Sm : conK1Post q * (certScheduleBaseActual.uMax + 1) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hK2Sm : (certScheduleBaseActual.c0 + conK2Post q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1)
    (hR0 : certScheduleBaseActual.R0 ≤ RB2)
    (hRB2 : 1 ≤ RB2) (hRB2LeR : RB2 ≤ R_bdy) (hRLeN : R_bdy ≤ n)
    (hm : 0 < m_micro) (hmRB2LeN : m_micro * RB2 ≤ n)
    (hRB2Bound : (RB2 : ℝ) ≤ (n : ℝ) ^ ((19 / 100 : ℝ) * certEps0))
    (hRbdyLo : (1 / 2 : ℝ) * (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0) ≤ (R_bdy : ℝ))
    (hRbdyHi : (R_bdy : ℝ) ≤ (n : ℝ) ^ ((20 / 100 : ℝ) * certEps0))
    (hLogRB2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 / 100 : ℝ) * certEps0))
    (hMLo : certScheduleBaseActual.Maux ≤ M) (hMHi : M ≤ certScheduleBaseActual.Mstk)
    (sgn : Bool) (r : ConResIdx n certScheduleBaseActual.R0 M_dir m_micro D₀ M)
    (hkActLe : conResKAct (N := Nat.floor (certMass * (n : ℝ))) q r ≤ k')
    (hk'j : k' ≤ j) (hj : j < Nat.floor (certMass * (n : ℝ)))
    {C_stk1 C_con R1_max H_sl_max P_thin_max c_Q ε_area C_rate : ℝ}
    (hCstk1 : 0 ≤ C_stk1) (hCcon : 0 ≤ C_con) (hR1NN : 0 ≤ R1_max) (hHslNN : 0 ≤ H_sl_max) (hPthinNN : 0 ≤ P_thin_max)
    (hcQ0 : 0 ≤ c_Q) (hε0 : 0 ≤ ε_area) (hεHalf : ε_area ≤ 1 / 2) (hCrate1 : 1 ≤ C_rate)
    (hRatesLe : R1_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) ∧ H_sl_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)) ∧ P_thin_max ≤ C_rate * (Real.log (n : ℝ) / (n : ℝ)))
    (hLogNRB2 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (RB2 : ℝ))
    (hTolHalf : 3 * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ (1 / 2 : ℝ) * ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0)))
    (hErrPickLe : 2 * ε_area + (6 / ((0.225 * certEpsDir) ^ Fintype.card (PaperBand1DirIdx certScheduleBaseActual.R0))) * c_Q * (egloEClock certScheduleBaseActual n j) ^ ((6 : ℝ) / 5) ≤ 1 / 10)
    (ω : Fin (Nat.floor (certMass * (n : ℝ)) + 1) → FullProcessState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
    (hProb : 0 < (markovPathSpace (fullThreeBandKernel (concretePaperSpecFull (by omega : 0 < n)
        certScheduleBaseActual.R0 M_dir RB2 certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1))
      (initFullState n (PaperBand1LineIdx n certScheduleBaseActual.R0))
      (Nat.floor (certMass * (n : ℝ)))).prob ω)
    (hNotAb : (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).aborted = false)
    (hDisj : Disjoint (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).placed)
    (hNonempty : ∀ c ∈ (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).A_cur j,
      ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet ∩ paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0)
    (hR1Le : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0,
      (concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1).targetRate j l ≤ R1_max)
    (hSlAll : ∀ u ∈ (ω ⟨j, Nat.lt_succ_of_le hj.le⟩).openSet,
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      band2DelProb spec j st u + band3DelProb spec j st u ≤ H_sl_max ∧ pThinOfState spec j st u ≤ P_thin_max)
    (hSlackAll : ∀ l : PaperBand1LineIdx n certScheduleBaseActual.R0, ((ω ⟨j, Nat.lt_succ_of_le hj.le⟩).lineState l).1 < 2 →
      let spec := concretePaperSpecFull (by omega : 0 < n) certScheduleBaseActual.R0 M_dir RB2
        certScheduleBaseActual.C0 certScheduleBaseActual.uMax certScheduleBaseActual.eta1
      let st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
      realHitProb (spec.A_cur j) (spec.pCell j) (fun c' => st.openSet ∩ spec.cellPts c') (spec.linePts l) ≤ spec.targetRate j l)
    (hHS : HighSlopeLineResBoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hStk1 : StkDepth1BoundAt (by omega : 0 < n) M_dir RB2 m_micro D₀ hm C_stk1 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hPreExt : PreExtBoundAt (by omega : 0 < n) M_dir RB2 j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotHaz : ¬ ruleExtBand2Hazard certScheduleBaseActual.R0 RB2 certScheduleBaseActual.C0
      certScheduleBaseActual.eta1 ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hNotQ : ¬ ruleGloEgloQ certScheduleBaseActual (by omega : 0 < n) M_dir RB2 c_Q
      ⟨j, Nat.lt_succ_of_le hj.le⟩ (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hScaleSum : ∀ c ∈ paperRefinedCellFinset certScheduleBaseActual.R0 M_dir, 0 < polyArea certScheduleBaseActual.R0 M_dir c →
      let m := egloMicroGridM certScheduleBaseActual n
      let hm' : 0 < m := egloMicroGridM_pos certScheduleBaseActual n
      let nonEmptySq := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
        (microSubCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir hm' ⟨c, ij.1, ij.2⟩).Nonempty
      (nonEmptySq.card : ℝ) * egloScaleB n m ≤
        3 * ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ))
    (hAreaAll : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      (paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card ≠ 0 →
      0 < polyArea certScheduleBaseActual.R0 M_dir c ∧
      |polyArea certScheduleBaseActual.R0 M_dir c * ((n : ℝ) ^ 2) /
        ((paperRefinedCellPts (by omega : 0 < n) certScheduleBaseActual.R0 M_dir c).card : ℝ) - 1| ≤ ε_area)
    (hConSame : ConTierBoundAt (by omega : 0 < n) M_dir RB2 R_bdy m_micro D₀ M hm C_con j (ω ⟨j, Nat.lt_succ_of_le hj.le⟩))
    (hQSlLo : ∀ c : PaperRefinedCell certScheduleBaseActual.R0,
      paperRefinedCellIsLive certScheduleBaseActual.R0 c →
      j ≤ paperRefinedCellExitTick n certScheduleBaseActual.R0 c →
      (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)) ≤ concreteQSlCell (by omega : 0 < n) M_dir RB2 j c)
    (hMomMicro : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / ((m_micro : ℝ) * (RB2 : ℝ))) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0)))
    (hMomBdy : (extMomentOrder n : ℝ) ≤
      ((n : ℝ) / (R_bdy : ℝ)) * (n : ℝ) ^ (-(1 - (96 / 100 : ℝ) * certEps0))) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let N := Nat.floor (certMass * (n : ℝ))
    let spec := concretePaperSpecFull hn p.R0 M_dir RB2 p.C0 p.uMax p.eta1
    let μ := markovPathSpace (fullThreeBandKernel spec) (initFullState n (PaperBand1LineIdx n p.R0)) N
    let ℱ := pathFiltration (FullProcessState n (PaperBand1LineIdx n p.R0)) N
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let K_ref := (paperRefinedCellFinset p.R0 M_dir).card
    let K_op : ℕ := 2 * p.Mstk + 1
    let c_beta : ℝ := (0.225 * certEpsDir) ^ D
    let C_w : ℝ := max 64 C_stk1
    let C_gbT : ℝ := 64 * (D : ℝ) + 27 * p.C0 * p.eta1 + 7 * (K_ref : ℝ)
    let C_bdy : ℝ := 2 * (D : ℝ) + 18 * p.C0 * p.eta1 + 6 * (K_ref : ℝ)
    let C_same : ℝ := (2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1)
    let C_tot : ℝ := 2000000 * (C_same + (C_bdy + C_gbT + 1) * C_w ^ p.Mstk)
    let C_pin : ℝ := max ((2 : ℝ) ^ (D * K_op) * C_con * (600 * (24 : ℝ) ^ p.Mstk + 1) * 2) (40000 * C_w ^ p.Mstk)
    let C_deltaQ : ℝ := conPsiEff + certAlphaDiscStepLip + 1
    let C_lip_ref : ℝ := ((p.Mstk + K_op * D + K_op : ℕ) : ℝ) * (320001 : ℝ) ^ (p.Mstk + K_op * D + K_op) * (p.uMax + 1 + C_deltaQ)
    let C_lip_W : ℝ := conBeta0Inv * Real.exp (2 * conK2Post q) *
      ((3 + p.Mstk + 2 * K_op * D + K_op : ℕ) : ℝ) *
      ((320002 : ℝ) * Real.exp (conK1Post q)) ^ (3 + p.Mstk + 2 * K_op * D + K_op) *
      (2 * p.c0 + 2 * conK2Post q + (2 * conK1Post q + 1) * (p.uMax + 1) * 320002 * Real.exp (conK1Post q) + C_deltaQ)
    let C_det : ℝ := (2 + 2 * p.c0) * C_lip_ref + 2 * C_lip_W
    let C_Fpl : ℝ := (2 : ℝ) ^ (D * K_op) * C_con
    let C_b1 : ℝ := (K_op : ℝ) * (40000 * C_w ^ p.Mstk)
    let C_gb : ℝ := (K_op : ℝ) * (C_tot + ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk))
    let C_Q : ℝ := 6 * (
      ((p.Mstk : ℝ) * C_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) +
      ((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) +
      (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2) +
      C_gb * ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) +
      (C_b1 * ((K_op : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * C_rate * C_Fpl) ^ 2) +
      C_det ^ 2)
    let Z := fun (_ : Unit) => conResPostZProc q hn M_dir RB2 R_bdy hm D₀ r sgn
    μ.condExp ℱ j (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω ≤
      C_Q * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * (conResVScale hn M_dir RB2 R_bdy hm D₀ r k') ^ 2 := by
  intro p hn N spec μ ℱ D K_ref K_op c_beta C_w C_gbT C_bdy C_same C_tot C_pin C_deltaQ C_lip_ref C_lip_W C_det C_Fpl C_b1 C_gb C_Q Z
  set st := ω ⟨j, Nat.lt_succ_of_le hj.le⟩
  set k_act := conResKAct (N := N) q r
  set vSc0 := conResVScale hn M_dir RB2 R_bdy hm D₀ r j
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hE : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n) : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hE
  have hInvN : 1 / (n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hLogGe1 hnPos.le
  have hCQ0 : 0 ≤ C_Q := by
    dsimp [C_Q, C_pin, C_Fpl, C_b1, C_gb, C_tot, C_same, C_bdy, C_gbT, C_w, C_det, C_lip_ref, C_lip_W, C_deltaQ, c_beta]
    unfold certEpsDir certAlphaDiscStepLip
    have := p.C0_pos; have := p.eta1_pos; have := p.c0_pos; have := p.huMax_ge1; have := conPsiEff_ge_two; have := conBeta0Inv_pos; have := conK1Post_pos q; have := conK2Post_pos q; positivity
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogNN : 0 ≤ Real.log (n : ℝ) := by linarith [hLogGe1]
  have hUmax0 : 0 < p.uMax := lt_of_lt_of_le zero_lt_one p.huMax_ge1
  have hCrate0 : 0 ≤ C_rate := by linarith [hCrate1]
  have hcBetaPos : 0 < c_beta := pow_pos (mul_pos (by norm_num) (by unfold certEpsDir; norm_num)) D
  have hCw0 : 0 ≤ C_w := le_trans (by norm_num) (le_max_left _ _)
  have hCFpl0 : 0 ≤ C_Fpl := mul_nonneg (pow_nonneg (by norm_num) _) hCcon
  have hCb10 : 0 ≤ C_b1 := mul_nonneg (Nat.cast_nonneg K_op) (mul_nonneg (by norm_num) (pow_nonneg hCw0 _))
  have hCpin0 : 0 ≤ C_pin := le_trans (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)) (le_max_right _ _)
  have hCgbT0 : 0 ≤ C_gbT := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
    (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg K_ref))
  have hCbdy0 : 0 ≤ C_bdy := add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg D))
    (mul_nonneg (mul_nonneg (by norm_num) p.C0_pos.le) p.eta1_pos.le)) (mul_nonneg (by norm_num) (Nat.cast_nonneg K_ref))
  have hCsame0 : 0 ≤ C_same := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
    (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
  have hCtot0 : 0 ≤ C_tot := mul_nonneg (by norm_num)
    (add_nonneg hCsame0 (mul_nonneg (add_nonneg (add_nonneg hCbdy0 hCgbT0) zero_le_one) (pow_nonneg hCw0 _)))
  have hCgb0 : 0 ≤ C_gb := mul_nonneg (Nat.cast_nonneg K_op)
    (add_nonneg hCtot0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCw0 _))))
  have hVS0 := conResVScale_pos (by omega) M_dir RB2 R_bdy hm D₀ r j
  have hAnti := conResVScale_anti (RB2 := RB2) (R_bdy := R_bdy) (by omega) hm r hk'j
  have hZId := conResPostZProc_identities q hn M_dir RB2 R_bdy hm D₀ r sgn
  -- If already retired at `≤ j`, `ΔZ_j ≡ 0`!
  by_cases hAlreadyRet : conResRetired r k_act (ω ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩) ∨
      ¬ (j < prefixStop (conResFullRetireRule (N := N) r) ω)
  · have hZero : μ.condExp ℱ j (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω = 0 := by
      refine condExp_zero_of_fiber_zero μ ℱ j _ ω fun ω' hH _ => ?_
      rw [hZId.2.2 j hj ω' (le_trans hkActLe hk'j), if_neg]
      · norm_num
      · rintro ⟨hNR, hLt⟩
        rcases hAlreadyRet with hR0' | hNotLt
        · apply hNR; have hEq := agree_of_pathFiltration_eq hj.le hH ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩ (le_trans hkActLe hk'j); rwa [hEq]
        · apply hNotLt; exact (decide_eq_decide.mp (prefixStop_gt_isMeasurable hj.le (conResFullRetireRule (N := N) r) ω ω' hH.symm)).mpr (Nat.lt_of_succ_lt hLt)
    rw [hZero]; exact mul_nonneg (mul_nonneg hCQ0 (by positivity)) (sq_nonneg _)
  push Not at hAlreadyRet; rcases hAlreadyRet with ⟨hNotRetAct, hjLtStop⟩
  have hNotRetJ : ¬ conResRetired r j st :=
    not_rule_of_lt_prefixStop (conResFullRetireRule (N := N) r) ω hjLtStop ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
  have hFib : μ.fiberProb ℱ j ω ≠ 0 := by
    have hPos : 0 < μ.fiberProb ℱ j ω := by
      unfold FinProbSpace.fiberProb
      have hS := Finset.single_le_sum (f := fun x => if ℱ.hist j x = ℱ.hist j ω then μ.prob x else 0)
        (fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl]) (Finset.mem_univ ω)
      simp only [↓reduceIte] at hS; exact lt_of_lt_of_le hProb hS
    exact hPos.ne'
  -- Express `E[(ΔZ_j)^2 | ℱ_j] ≤ ∑ s, oneStepWeight s * (if ¬ ret(j+1) then (ΔG_j(s))^2 else 0)`!
  have hCondSq : μ.condExp ℱ j (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω ≤
      ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        (if ¬ conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then
          (conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
           conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j st) ^ 2
        else 0) := by
    have hLeFib : μ.condExp ℱ j (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω ≤
        μ.condExp ℱ j (fun ω' =>
          if ¬ conResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) then
            (conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) -
             conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j st) ^ 2 else 0) ω := by
      rw [← sub_nonpos, ← finProb_condExp_sub μ ℱ j]
      unfold FinProbSpace.condExp; rw [if_neg hFib]
      refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun ω' _ => ?_) (by unfold FinProbSpace.fiberProb; exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact μ.prob_nonneg x; exact le_rfl])
      split_ifs with hH
      · refine mul_nonpos_of_nonneg_of_nonpos (μ.prob_nonneg ω') ?_
        have hAtJ : ω' ⟨j, Nat.lt_succ_of_le hj.le⟩ = st := agree_of_pathFiltration_eq hj.le hH ⟨j, Nat.lt_succ_of_le hj.le⟩ le_rfl
        dsimp only [Z]
        rw [hZId.2.2 j hj ω' (le_trans hkActLe hk'j), hAtJ]
        by_cases hC : ¬ conResRetired r k_act (ω' ⟨k_act, Nat.lt_succ_of_le (conResKAct_le_N q r)⟩) ∧ j + 1 < prefixStop (conResFullRetireRule (N := N) r) ω'
        · have hNR1 : ¬ conResRetired r (j + 1) (ω' ⟨j + 1, Nat.succ_lt_succ hj⟩) :=
            not_rule_of_lt_prefixStop (conResFullRetireRule (N := N) r) ω' hC.2 ⟨j + 1, Nat.succ_lt_succ hj⟩ le_rfl
          rw [if_pos hC, if_pos hNR1, sub_self]
        · rw [if_neg hC]; split_ifs <;> simp [sq_nonneg]
      · exact le_rfl
    exact le_trans hLeFib (le_of_eq (fullThreeBandKernel_oneStep_expect_eq_sum_oneStepWeight spec hj
      (fun s => if ¬ conResRetired r (j + 1) s then (conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn (j + 1) s - conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j st) ^ 2 else 0) ω hFib hNotAb hNonempty))
  -- Setup the 6 stochastic/deterministic components for `OneStepOutcome s`!
  have hInvSt := (fullThreeBandKernel_stateInvariant_of_prob_pos spec ω hProb).2.2 j hj.le
  have hInv1 := fullThreeBandKernel_fullBand1Invariant_of_prob_pos spec ω hProb j hj.le
  have hRetEx := conRes_bdyLive_of_not_retired r j st hNotRetJ
  have hOpenLive := hRetEx.1; have hBdyLive := hRetEx.2
  let F_pl := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ r.template.placedSlots, f i ∈ st.placed) ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet)
  let P_old : Finset (Fin r.pathLen) := Finset.univ.filter fun u => r.template.midPlaced u = true
  let F_cre (j_mid : Fin r.pathLen) (w : Fin n × Fin n) := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
    (∀ i ∈ conFreeSlots r {j_mid}, IsSlotActiveAt st P_old i (f i)) ∧ f (midSlot j_mid) = w
  let F_b1 (l : PaperBand1LineIdx n p.R0) := F_pl.filter fun f =>
    ∃ i ∈ r.freeOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept
  let F_gb (w : Fin n × Fin n) := F_pl.filter fun f => ∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed w
  let N_l : PaperBand1LineIdx n p.R0 → ℝ := fun l => ((F_b1 l).card : ℝ)
  let N_u : (Fin n × Fin n) → ℝ := fun u => ((F_pl.filter fun f => ∃ i ∈ r.freeOpenSlots, f i = u).card : ℝ)
  let X_cre : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s => ∑ j_mid ∈ P_old, ((F_cre j_mid s.1).card : ℝ)
  let X_b1r : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s => ∑ l : PaperBand1LineIdx n p.R0, if s.1 ∈ spec.linePts l then N_l l else 0
  let X_b1v : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s => ∑ l : PaperBand1LineIdx n p.R0, if s.2.1 l = true then N_l l else 0
  let X_gb : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s =>
    if ¬ conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then ((F_gb s.1).card : ℝ) else 0
  let X_th : OneStepOutcome n (PaperBand1LineIdx n p.R0) → ℝ := fun s => ∑ u : Fin n × Fin n, if s.2.2 u = true then N_u u else 0
  set X_det : ℝ := C_det * (Real.log (n : ℝ) / (n : ℝ)) * vSc0
  have hDet := conResVRef_and_barrier_oneStep_lip (RB2 := RB2) (R_bdy := R_bdy) q hQD hn8 hM hDiv80k hMSize hnSize hLogSm hK1Sm hK2Sm hm hMHi hj r
  -- Pointwise bound on every `s` with `s.1 ∈ st.openSet` and `¬ ret(j + 1)`: `|ΔG_j(s)| ≤ X_cre + X_b1r + X_b1v + X_gb + X_th + X_det`!
  have hPtBound : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), s.1 ∈ st.openSet →
      ¬ conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) →
      |conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
       conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j st| ≤
      X_cre s + X_b1r s + X_b1v s + X_gb s + X_th s + X_det := by
    intro s hwO hNR1
    set next := stepFromCoins spec.linePts st s.1 s.2.1 s.2.2
    have hVChg : |conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r next - conResRawCount hn p.R0 M_dir RB2 R_bdy hm D₀ r st| ≤
        X_cre s + X_b1r s + X_b1v s + X_gb s + X_th s := by
      let chgL := Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l ∨ s.2.1 l = true
      let thU := Finset.univ.filter fun u : Fin n × Fin n => s.2.2 u = true
      have hSub : (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f =>
            (if IsBand3StateValidRes r.template r.isPinnedSlot next f then (1 : ℝ) else 0) ≠
            (if IsBand3StateValidRes r.template r.isPinnedSlot st f then (1 : ℝ) else 0)) ⊆
          P_old.biUnion (fun j_mid => F_cre j_mid s.1) ∪ chgL.biUnion F_b1 ∪ F_gb s.1 ∪ thU.biUnion (fun u => F_pl.filter fun f => ∃ i ∈ r.freeOpenSlots, f i = u) := by
        intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hNe⟩
        have hInj := (Finset.mem_filter.mp hfG).2.1
        by_cases hInPl : f ∈ F_pl
        · have hAllOp := (Finset.mem_filter.mp hInPl).2.2
          by_cases hHitB1 : ∃ i ∈ r.freeOpenSlots, ∃ d : PaperBand1DirIdx p.R0,
              s.1 ∈ spec.linePts (band1LineOfPtDir d (f i)) ∨ s.2.1 (band1LineOfPtDir d (f i)) = true
          · rcases hHitB1 with ⟨i, hi, d, hd⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨band1LineOfPtDir d (f i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
                Finset.mem_filter.mpr ⟨hInPl, i, hi, mem_latticeLinePts_band1LineOfPtDir d (f i)⟩⟩)))
          · push Not at hHitB1
            by_cases hGB : ∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed s.1
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hInPl, hGB⟩))
            · push Not at hGB
              by_cases hTh : ∃ i ∈ r.freeOpenSlots, s.2.2 (f i) = true
              · rcases hTh with ⟨i, hi, hT⟩
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩,
                  Finset.mem_filter.mpr ⟨hInPl, i, hi, rfl⟩⟩)
              · push Not at hTh
                -- None of Band-1 hit, geomBlocked, or thin happened → `indF f next = indF f st`!
                exfalso; apply hNe; refine if_congr ?_ rfl rfl
                have hStay : ∀ i ∈ r.freeOpenSlots, f i ∈ next.openSet ∧ siteStateSig next (f i) = siteStateSig st (f i) := fun i hi => by
                  have hNoB23 : s.1 ∉ band23KillerSet spec st (f i) := fun hIn => by
                    have hS := (Finset.mem_inter.mp (band23KillerSet_subset_open_geomBlocked_gen spec (fun _ _ _ h => h.2.2.2.1) st (f i) hIn)).2
                    apply hGB i hi; rcases (Finset.mem_filter.mp hS).2 with hEq | ⟨p₀, hpPl, hCol⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hEq.symm⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
                  have hOp := (stepFromCoins_site_open_iff spec (fun _ => rfl) (fun _ _ _ h => h.2.2.2.1) st hInv1
                    (hAllOp i hi) hwO s.2.1 s.2.2).mpr ⟨hNoB23, Bool.eq_false_iff.mpr (hTh i hi), fun d _ hH => by rcases hH with h1 | h2; exact (hHitB1 i hi d).1 h1; exact (hHitB1 i hi d).2 h2⟩
                  refine ⟨hOp, funext fun d => ?_⟩
                  have hNoH : ¬ (s.1 ∈ spec.linePts (band1LineOfPtDir d (f i)) ∨ s.2.1 (band1LineOfPtDir d (f i)) = true) :=
                    not_or.mpr (hHitB1 i hi d)
                  cases hS : siteStateSig st (f i) d
                  · rw [stepFromCoins_site_sig_eq spec (fun _ => rfl) st hInv1 (hAllOp i hi) s.1 s.2.1 s.2.2 d hS, decide_eq_false hNoH]
                  · exact stepFromCoins_site_sig_stay_true spec.linePts st (f i) s.1 s.2.1 s.2.2 d hS hNoH
                constructor
                · intro hV'; refine ⟨fun i _ hPl => (Finset.mem_filter.mp hInPl).2.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPl⟩), fun i hNP hOp => ?_⟩
                  have hiM : i ∈ r.freeOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hNP⟩
                  exact ⟨hAllOp i hiM, (hStay i hiM).2.symm.trans (hV'.2 i hNP hOp).2⟩
                · intro hV; refine ⟨fun i hNP hPl => Finset.mem_insert_of_mem (hV.1 i hNP hPl), fun i hNP hOp => ?_⟩
                  have hiM : i ∈ r.freeOpenSlots := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOp⟩, hNP⟩
                  exact ⟨(hStay i hiM).1, (hStay i hiM).2.trans (hV.2 i hNP hOp).2⟩
        · have hSt0 : ¬ IsBand3StateValidRes r.template r.isPinnedSlot st f := fun hV => hInPl
            (Finset.mem_filter.mpr ⟨hfG, fun i hi => hV.1 i (r.not_isPinnedSlot_of_mem_placedSlots hi) (Finset.mem_filter.mp hi).2,
              fun i hi => (hV.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1⟩)
          have hVal' : IsBand3StateValidRes r.template r.isPinnedSlot next f := by
            by_contra hN; rw [if_neg hN, if_neg hSt0] at hNe; exact hNe rfl
          have hAllOp : ∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet := fun i hi =>
            stepFromCoins_openSet_subset spec.linePts st s.1 s.2.1 s.2.2
              (hVal'.2 i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
          have hNotAllPl : ¬ ∀ i ∈ r.template.placedSlots, f i ∈ st.placed := fun hPl => hInPl (Finset.mem_filter.mpr ⟨hfG, hPl, hAllOp⟩)
          push Not at hNotAllPl; rcases hNotAllPl with ⟨i₀, hi₀Pl, hi₀Not⟩
          have hN := hVal'.1 i₀ (r.not_isPinnedSlot_of_mem_placedSlots hi₀Pl) (Finset.mem_filter.mp hi₀Pl).2
          have hfi₀W : f i₀ = s.1 := (Finset.mem_insert.mp hN).resolve_right hi₀Not
          have hi₀Odd : i₀.1 % 2 = 1 := by
            have hP := (Finset.mem_filter.mp hi₀Pl).2; unfold Band3PathTemplateRes.isPlaced at hP; split_ifs at hP with hO; exact hO
          let j_mid : Fin r.pathLen := ⟨i₀.1 / 2, by have := i₀.2; omega⟩
          have hi₀Mid : i₀ = midSlot j_mid := Fin.ext (by dsimp [midSlot, j_mid]; omega)
          have hjM : j_mid ∈ P_old := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hP := (Finset.mem_filter.mp hi₀Pl).2; rwa [hi₀Mid, Band3PathTemplateRes.isPlaced_midSlot] at hP⟩
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨j_mid, hjM, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hi₀Mid ▸ hfi₀W⟩⟩)))
          unfold IsSlotActiveAt; by_cases hPl : ∃ t' ∈ P_old, i = midSlot t'
          · rw [if_pos hPl]; rcases hPl with ⟨t', ht', rfl⟩
            have htNe : midSlot t' ≠ i₀ := fun h => (Finset.mem_filter.mp hi).2.2 j_mid (Finset.mem_singleton_self _) (h.trans hi₀Mid)
            have htPl : midSlot t' ∈ r.template.placedSlots := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp ht').2⟩
            have hNt := hVal'.1 (midSlot t') (r.not_isPinnedSlot_of_mem_placedSlots htPl) (Finset.mem_filter.mp htPl).2
            exact (Finset.mem_insert.mp hNt).resolve_left fun hEq => htNe (hInj (hEq.trans hfi₀W.symm))
          · rw [if_neg hPl]
            refine hAllOp i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
            unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
            · by_contra hT; push Not at hT
              exact hPl ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            · rfl
      have hChgL : (∑ l ∈ chgL, N_l l) ≤ X_b1r s + X_b1v s := by
        dsimp only [X_b1r, X_b1v, chgL]; rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ => by
          dsimp only [N_l]; by_cases h1 : s.1 ∈ spec.linePts l <;> by_cases h2 : s.2.1 l = true <;> simp [h1, h2, Nat.cast_nonneg]
      have hThU : (∑ u ∈ thU, N_u u) = X_th s := by dsimp only [X_th, thU]; rw [Finset.sum_filter]
      have hGBEq : ((F_gb s.1).card : ℝ) = X_gb s := by dsimp only [X_gb]; rw [if_pos hNR1]
      unfold conResRawCount band3PathCountRes; rw [← Finset.sum_sub_distrib]
      calc |∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, _|
          ≤ ∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f =>
              (if IsBand3StateValidRes r.template r.isPinnedSlot next f then (1 : ℝ) else 0) ≠
              (if IsBand3StateValidRes r.template r.isPinnedSlot st f then (1 : ℝ) else 0))).card : ℝ) := by
            have hC : (∑ f ∈ conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r,
                if (if IsBand3StateValidRes r.template r.isPinnedSlot next f then (1 : ℝ) else 0) ≠
                   (if IsBand3StateValidRes r.template r.isPinnedSlot st f then (1 : ℝ) else 0) then (1 : ℝ) else 0) =
                (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter (fun f =>
                  (if IsBand3StateValidRes r.template r.isPinnedSlot next f then (1 : ℝ) else 0) ≠
                  (if IsBand3StateValidRes r.template r.isPinnedSlot st f then (1 : ℝ) else 0))).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [← hC]
            refine Finset.sum_le_sum fun f _ => ?_
            by_cases h1 : IsBand3StateValidRes r.template r.isPinnedSlot next f <;>
              by_cases h2 : IsBand3StateValidRes r.template r.isPinnedSlot st f <;> simp [h1, h2]
        _ ≤ X_cre s + (∑ l ∈ chgL, N_l l) + ((F_gb s.1).card : ℝ) + ∑ u ∈ thU, N_u u := by
            have h1 := Finset.card_le_card hSub
            have h2 := le_trans h1 (Finset.card_union_le _ _)
            have h3 := le_trans h2 (Nat.add_le_add_right (Finset.card_union_le _ _) _)
            have h4 := le_trans h3 (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
            have h5 := le_trans h4 (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le) _) Finset.card_biUnion_le)
            dsimp only [X_cre, N_l, N_u]; exact_mod_cast h5
        _ ≤ X_cre s + X_b1r s + X_b1v s + X_gb s + X_th s := by linarith
    have hTri := conResPostRawG_abs_diff_le (RB2 := RB2) (R_bdy := R_bdy) q hn hm r sgn j next st
    dsimp only [X_det, vSc0]; linarith [hTri, hVChg, hDet]
  -- Cauchy-Schwarz `(a1 + a2 + a3 + a4 + a5 + a6)^2 ≤ 6 * ∑ ai^2`!
  have hCS6 := sum6_sq_le
  have hSumSq : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s *
        (if ¬ conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) then
          (conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
           conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j st) ^ 2 else 0)) ≤
      6 * ((∑ s, oneStepWeight spec j st s * (X_cre s) ^ 2) +
           (∑ s, oneStepWeight spec j st s * (X_b1r s) ^ 2) +
           (∑ s, oneStepWeight spec j st s * (X_b1v s) ^ 2) +
           (∑ s, oneStepWeight spec j st s * (X_gb s) ^ 2) +
           (∑ s, oneStepWeight spec j st s * (X_th s) ^ 2) + X_det ^ 2) := by
    have hDetSum : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_det ^ 2) = X_det ^ 2 := by
      rw [← Finset.sum_mul, oneStepWeight_sum_one spec j st hNonempty, one_mul]
    rw [← hDetSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hW0 := oneStepWeight_nonneg spec j st s
    by_cases hwO : s.1 ∈ st.openSet
    · by_cases hNR1 : ¬ conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
      · rw [if_pos hNR1]
        have hP := hPtBound s hwO hNR1
        have hSq : (conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) -
            conResPostRawG q hn M_dir RB2 R_bdy hm D₀ r sgn j st) ^ 2 ≤ (X_cre s + X_b1r s + X_b1v s + X_gb s + X_th s + X_det) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP 2
        have h6 := hCS6 (X_cre s) (X_b1r s) (X_b1v s) (X_gb s) (X_th s) X_det
        have hM := mul_le_mul_of_nonneg_left (le_trans hSq h6) hW0
        linarith
      · rw [if_neg hNR1, mul_zero]
        exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg hW0 (sq_nonneg _)) (mul_nonneg hW0 (sq_nonneg _)))
          (mul_nonneg hW0 (sq_nonneg _))) (mul_nonneg hW0 (sq_nonneg _)))
          (mul_nonneg hW0 (sq_nonneg _))) (mul_nonneg hW0 (sq_nonneg _)))
    · have hWZ : oneStepWeight spec j st s = 0 := by
        unfold oneStepWeight oneStepPickProb
        have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
        rw [hP0, zero_mul, zero_mul]
      simp [hWZ]
  -- Shared reusable bounds on `|F_pl|`, `N_l l`, `N_u u`:
  have hOpLe : (r.freeOpenSlots.card : ℝ) ≤ (K_op : ℝ) := by
    have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
    exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; (try dsimp [K_op, p] at *); omega)
  have hFplCard : (F_pl.card : ℝ) ≤ C_Fpl * vSc0 := by
    have hBase := conRes_Fpl_card_le (by omega) hm hCcon st hConSame r hOpenLive (by cases r <;> exact hBdyLive)
    have hPow : (2 : ℝ) ^ (D * (2 * M + 1)) ≤ (2 : ℝ) ^ (D * K_op) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by dsimp [K_op, p]; omega))
    have hM := mul_le_mul_of_nonneg_right hPow (mul_nonneg hCcon hVS0.le)
    dsimp only [C_Fpl, vSc0]; dsimp only at hBase; rw [mul_assoc] at hBase ⊢; exact le_trans hBase hM
  have hNlLe : ∀ l : PaperBand1LineIdx n p.R0, 0 ≤ N_l l ∧ N_l l ≤ C_b1 * (1 / (RB2 : ℝ)) * vSc0 := fun l => by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hSub : F_b1 l ⊆ r.freeOpenSlots.biUnion fun iStar =>
        (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
          (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfPl, iStar, hiStar, hfL⟩
      rcases Finset.mem_filter.mp hfPl with ⟨hfG, hfPlA, hfOpA⟩
      refine Finset.mem_biUnion.mpr ⟨iStar, hiStar, Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hfL⟩⟩
      unfold IsSlotActiveAt; by_cases hP : ∃ u ∈ P_old, i = midSlot u
      · rw [if_pos hP]; rcases hP with ⟨u, hu, rfl⟩
        exact hfPlA (midSlot u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hu).2⟩)
      · rw [if_neg hP]
        refine hfOpA i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
        unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
        · by_contra hT; push Not at hT
          exact hP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
        · rfl
    have hCwM : C_w ^ M ≤ C_w ^ p.Mstk := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi
    have hEachI : ∀ iStar ∈ r.freeOpenSlots,
        (((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r ∅, IsSlotActiveAt st P_old i (f i)) ∧ f iStar ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
        (40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0 := fun iStar hiStar => by
      have hB := card_conBase_band1_pin_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyHi
        hCstk1 hInvSt hDisj hHS hStk1 hPreExt hQSlLo hMomMicro hMomBdy hMLo hMHi r (by cases r <;> exact hBdyLive) P_old iStar
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hiStar).2, fun _ h => (Finset.notMem_empty _ h).elim⟩)
        (by rintro ⟨u, hu, rfl⟩; have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hiStar).1).2; rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp hu).2] at hF; cases hF)
        (fun i hi hNP => by
          refine hOpenLive i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
          unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
          · by_contra hT; push Not at hT
            exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
          · rfl) l
      have hSc := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm r
      have h0 : 0 ≤ (40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)) (div_nonneg zero_le_one hRB2Pos.le)
      calc _ ≤ ((40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ))) * (conResGeoFloor r * ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) :=
            le_trans (by linarith [hB]) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCwM (by norm_num)) (div_nonneg zero_le_one hRB2Pos.le))
              (mul_nonneg (conResGeoFloor_pos (by omega) r).le (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le)))
        _ ≤ _ := mul_le_mul_of_nonneg_left hSc h0
    calc N_l l ≤ ∑ _i ∈ r.freeOpenSlots, ((40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0) :=
          le_trans (by dsimp only [N_l]; exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le) (Finset.sum_le_sum hEachI)
      _ = (r.freeOpenSlots.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have h0 : 0 ≤ (40000 * C_w ^ p.Mstk) * (1 / (RB2 : ℝ)) * vSc0 :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)) (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le
          dsimp only [C_b1]; simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hOpLe h0
  let d₀ : PaperBand1DirIdx p.R0 := ⟨(1, 0), by
    unfold paperBand1DirFinset
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by have := p.R0_pos; omega⟩⟩, Or.inl ⟨Nat.succ_le_of_lt p.R0_pos, Or.inl rfl⟩⟩⟩
  have hNuLe : ∀ u : Fin n × Fin n, 0 ≤ N_u u ∧ N_u u ≤ C_b1 * (1 / (RB2 : ℝ)) * vSc0 := fun u => by
    refine ⟨Nat.cast_nonneg _, le_trans ?_ (hNlLe (band1LineOfPtDir d₀ u)).2⟩
    have hSub : F_pl.filter (fun f => ∃ i ∈ r.freeOpenSlots, f i = u) ⊆ F_b1 (band1LineOfPtDir d₀ u) := fun f hf => by
      rcases Finset.mem_filter.mp hf with ⟨hfP, i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨hfP, i, hi, mem_latticeLinePts_band1LineOfPtDir d₀ (f i)⟩
    dsimp only [N_u, N_l]; exact_mod_cast Finset.card_le_card hSub
  -- Bound each of the 6 second moments!
  -- (1) `E[X_cre^2] ≤ M_cre * E[X_cre]`!
  have hQ1 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_cre s) ^ 2) ≤
      ((p.Mstk : ℝ) * C_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hMax : ∀ s, 0 ≤ X_cre s ∧ X_cre s ≤ (p.Mstk : ℝ) * C_pin * (1 / (RB2 : ℝ)) * vSc0 := fun s => by
      refine ⟨Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
      have hEach : ∀ j_mid ∈ P_old, ((F_cre j_mid s.1).card : ℝ) ≤ C_pin * (1 / (RB2 : ℝ)) * vSc0 := fun j_mid hjM => by
        have hPin := card_conBase_pin_le hn8 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
          hCstk1 hCcon hInvSt hDisj hHS hStk1 hPreExt hConSame hQSlLo hMomMicro hMomBdy hMLo hMHi r (by cases r <;> exact hBdyLive)
          P_old ({j_mid} : Finset _) (Finset.singleton_nonempty j_mid)
          (fun i hi hNP => by
            refine hOpenLive i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (Finset.mem_filter.mp hi).2.1⟩)
            unfold Band3PathTemplateRes.isPlaced; split_ifs with hOdd
            · by_contra hT; push Not at hT
              exact hNP ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hT⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
            · rfl) (fun _ => s.1)
        simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at hPin
        have hMidFree : midSlot j_mid ∈ conFreeSlots r ∅ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          r.not_isPinnedSlot_of_mem_placedSlots (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact (Finset.mem_filter.mp hjM).2⟩),
          fun _ h => (Finset.notMem_empty _ h).elim⟩
        have hSetEq : conFreeSlots r ∅ = insert (midSlot j_mid) (conFreeSlots r {j_mid}) := by
          ext i; simp only [conFreeSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, false_implies, implies_true, and_true, Finset.mem_insert, Finset.mem_singleton, forall_eq]
          by_cases hEq : i = midSlot j_mid
          · subst hEq; simp [(Finset.mem_filter.mp hMidFree).2.1]
          · simp [hEq]
        have hNotIn : midSlot j_mid ∉ conFreeSlots r {j_mid} := fun h => (Finset.mem_filter.mp h).2.2 j_mid (Finset.mem_singleton_self _) rfl
        have hProdEq : (conResGeoFloor r / (n : ℝ)) * ∏ i ∈ conFreeSlots r {j_mid}, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i =
            conResGeoFloor r * ∏ i ∈ conFreeSlots r ∅, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i := by
          rw [hSetEq, Finset.prod_insert hNotIn]; unfold slotWtAt; rw [if_pos ⟨j_mid, hjM, rfl⟩]; ring
        have hSc := conRes_slotWtAt_prod_le_vScale (RB2 := RB2) (R_bdy := R_bdy) (k := j) hn hm r
        have hCpLe : max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * C_w ^ M) ≤ C_pin := max_le_max
          (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))) hCcon)
            (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) hMHi])
            (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
            (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)) (by norm_num))
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi) (by norm_num))
        calc ((F_cre j_mid s.1).card : ℝ)
            ≤ max ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) * 2) (40000 * C_w ^ M) * (1 / (RB2 : ℝ)) *
                ((conResGeoFloor r / (n : ℝ)) * ∏ i ∈ conFreeSlots r {j_mid}, slotWtAt hn M_dir RB2 j m_micro D₀ r.pathLen P_old r.template.region i) := by linarith [hPin]
          _ ≤ C_pin * (1 / (RB2 : ℝ)) * vSc0 := by
              rw [hProdEq]; exact mul_le_mul (mul_le_mul_of_nonneg_right hCpLe (div_nonneg zero_le_one hRB2Pos.le)) hSc
                (mul_nonneg (conResGeoFloor_pos (by omega) r).le (Finset.prod_nonneg fun _ _ => (slotWtAt_pos _ _ _ _ _ _ _ _ _ _).le))
                (mul_nonneg hCpin0 (div_nonneg zero_le_one hRB2Pos.le))
      have hPoldLe : (P_old.card : ℝ) ≤ (p.Mstk : ℝ) := by
        have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
        exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact hPL)
      calc X_cre s ≤ ∑ _j ∈ P_old, (C_pin * (1 / (RB2 : ℝ)) * vSc0) := Finset.sum_le_sum hEach
        _ = (P_old.card : ℝ) * (C_pin * (1 / (RB2 : ℝ)) * vSc0) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have h0 : 0 ≤ C_pin * (1 / (RB2 : ℝ)) * vSc0 := mul_nonneg (mul_nonneg hCpin0 (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hPoldLe h0
    have hExp : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_cre s) ≤
        ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * (1 / (n : ℝ)) * vSc0 := by
      have hSwap : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_cre s) =
          ∑ j_mid ∈ P_old, ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ) := by
        dsimp only [X_cre]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hSwap]
      have hEachJ : ∀ j_mid ∈ P_old,
          (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ)) ≤
          (2 * p.uMax / c_beta) * C_Fpl * (1 / (n : ℝ)) * vSc0 := fun j_mid hjM => by
        set i₀ := midSlot j_mid; set c₀ := band3RegionResCell (r.template.region i₀)
        have hPlJ : r.template.midPlaced j_mid = true := (Finset.mem_filter.mp hjM).2
        have hi₀NP := r.not_isPinnedSlot_of_mem_placedSlots (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Band3PathTemplateRes.isPlaced_midSlot]; exact hPlJ⟩)
        by_cases hAct : c₀ ∈ spec.A_cur j
        · have hPropC0 := paperRefinedCell_active_properties hj hAct
          have hC0NE : (paperRefinedCellPts hn p.R0 M_dir c₀).card ≠ 0 := by
            have h1 := hNonempty c₀ hAct; intro h0; apply h1; rw [Finset.card_eq_zero.mp h0, Finset.inter_empty, Finset.card_empty]
          have hBetaTotGe : c_beta ≤ ∏ d : PaperBand1DirIdx p.R0, band1BetaTotStep M_dir n j d.1 (c₀.band1Band d) := by
            dsimp only [c_beta]
            rw [show (0.225 * certEpsDir) ^ D = ∏ _d : PaperBand1DirIdx p.R0, (0.225 * certEpsDir) by rw [Finset.prod_const, Finset.card_univ]]
            refine Finset.prod_le_prod₀ (fun _ _ => by unfold certEpsDir; positivity) fun d _ => ?_
            have hΛ0 : 0 ≤ band1CumLoadStep M_dir n j d.1 (c₀.band1Band d) := band1CumLoadStepGen_nonneg _ _ _ _ _ _ _ _
            have hCap : band1CumLoadStep M_dir n j d.1 (c₀.band1Band d) ≤ 2 - 0.45 * certEpsDir := by
              have hEnd := band1CumLoadStep_le_cap_of_dirCap hn hM hDiv80k (fun d' hd' x y => (certM400_all_directions_pure d' hd' x y).1) hMSize hnSize d (c₀.band1Band d)
              have hMono : band1CumLoadStep M_dir n j d.1 (c₀.band1Band d) ≤ band1CumLoadStep M_dir n N d.1 (c₀.band1Band d) := by
                unfold band1CumLoadStep band1CumLoadStepGen
                exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le) fun s _ _ => (band1TildeLambdaGen_pos _ _ _ _ _ _).le) (by positivity)
              have h45 : (45 / 100 : ℝ) = (0.45 : ℝ) := by norm_num
              rw [h45] at hEnd; exact le_trans hMono hEnd
            exact betaTotOf_band1ParamOfLoad_ge_of_cap hΛ0 hCap
          have hPM := (pickC_mul_qHat_sub_u_div_sq_le p (by omega) M_dir RB2 hcQ0 hcBetaPos hε0 hεHalf hScaleSum
            ⟨j, Nat.lt_succ_of_le hj.le⟩ hj (pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩) hNotQ hTolHalf c₀ (hAreaAll c₀) hBetaTotGe hC0NE).1 hAct
          set pickC0 := spec.pCell j c₀ / ((st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀).card : ℝ)
          have hPickNN : 0 ≤ pickC0 := div_nonneg (spec.hp0 j c₀ hAct) (Nat.cast_nonneg _)
          have hPickScale : pickC0 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) ≤ (2 * p.uMax / c_beta) * (1 / (n : ℝ)) := by
            have huLe : unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀ ≤ p.uMax := by
              have h1 := stage_cell_velocity_le (certStageOfStep n j) c₀; have hU : p.uMax = 165000 := certScheduleBaseActual_uMax; linarith [h1, hU]
            have h1 := hPM.2; rw [if_pos hAct] at h1
            have h2 : (1 + (2 * ε_area + 6 / c_beta * c_Q * egloEClock p n j ^ ((6 : ℝ) / 5))) *
                (unifiedStageCellVelGen (gridTreeGet certStageGrid) (gridTreeGet certValGrid) certStageMass (certStageOfStep n j) c₀ / ((n : ℝ) * c_beta)) ≤
                2 * (p.uMax / ((n : ℝ) * c_beta)) :=
              mul_le_mul (by dsimp only [c_beta, D, p]; linarith [hErrPickLe])
                (div_le_div_of_nonneg_right huLe (mul_nonneg hnPos.le hcBetaPos.le))
                (div_nonneg (unifiedStageCellVelGen_nonneg _ _ _ _ _) (mul_nonneg hnPos.le hcBetaPos.le)) (by norm_num)
            have hEq : 2 * (p.uMax / ((n : ℝ) * c_beta)) = (2 * p.uMax / c_beta) * (1 / (n : ℝ)) := by ring
            exact le_trans h1 (hEq ▸ h2)
          let F_new := (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
            (∀ i ∈ conFreeSlots r {j_mid}, IsSlotActiveAt st P_old i (f i)) ∧ f i₀ ∈ st.openSet
          have hSumEq : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ)) =
              pickC0 * (F_new.card : ℝ) := by
            have hF1 : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
                oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ) =
                ∑ f ∈ F_new, if s.1 = f i₀ then oneStepWeight spec j st s else 0 := fun s => by
              by_cases hwO : s.1 ∈ st.openSet
              · have hCard : ((F_cre j_mid s.1).card : ℝ) = ∑ f ∈ F_new, if s.1 = f i₀ then (1 : ℝ) else 0 := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2
                  ext f; simp only [F_cre, F_new, Finset.mem_filter]; constructor
                  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3.symm ▸ hwO⟩, h3.symm⟩
                  · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3.symm⟩
                rw [hCard, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
              · have hWZ : oneStepWeight spec j st s = 0 := by
                  unfold oneStepWeight oneStepPickProb
                  have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
                    Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
                  rw [hP0, zero_mul, zero_mul]
                simp [hWZ]
            simp_rw [hF1]; rw [Finset.sum_comm]
            have hEachF : ∀ f ∈ F_new, (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 = f i₀ then oneStepWeight spec j st s else 0) = pickC0 := fun f hf => by
              have hS : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 = f i₀ then oneStepWeight spec j st s else 0) =
                  ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ ({f i₀} : Finset _) then oneStepWeight spec j st s else 0 :=
                Finset.sum_congr rfl fun s _ => by simp
              rw [hS, oneStepWeight_realHit, ← oneStepPickProb_sum_subset]
              have hIn : f i₀ ∈ st.openSet ∩ paperRefinedCellPts hn p.R0 M_dir c₀ := Finset.mem_inter.mpr
                ⟨(Finset.mem_filter.mp hf).2.2, band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.1 i₀ hi₀NP)⟩
              have hP1 : (∑ w : Fin n × Fin n, if w ∈ ({f i₀} : Finset _) then oneStepPickProb spec j st w else 0) =
                  oneStepPickProb spec j st (f i₀) := by simp
              rw [hP1, oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c₀ (f i₀) hIn, if_pos hAct]
            rw [Finset.sum_congr rfl hEachF, Finset.sum_const, nsmul_eq_mul, mul_comm]
          -- Bound `F_new.card ≤ C_Fpl * (n * qSl c₀) * vSc0`!
          have hFnewCard : (F_new.card : ℝ) ≤ C_Fpl * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * vSc0 := by
            have hSubStd : F_new ⊆ (conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ r).filter fun f =>
                (∀ i ∈ r.template.placedSlots.erase i₀, f i ∈ st.placed) ∧ f i₀ ∈ st.openSet ∧ (∀ i ∈ r.freeOpenSlots, f i ∈ st.openSet) := by
              intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfG, hfAct, hMidO⟩
              refine Finset.mem_filter.mpr ⟨hfG, fun i hi => ?_, hMidO, fun i hi => ?_⟩
              · rcases Finset.mem_erase.mp hi with ⟨hiNe, hiPl⟩
                have hiFree : i ∈ conFreeSlots r {j_mid} := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  r.not_isPinnedSlot_of_mem_placedSlots hiPl, fun t ht hEq => hiNe (hEq.trans (congrArg midSlot (Finset.mem_singleton.mp ht)))⟩
                have hA := hfAct i hiFree; unfold IsSlotActiveAt at hA
                have hiOdd : i.1 % 2 = 1 := by have hP := (Finset.mem_filter.mp hiPl).2; unfold Band3PathTemplateRes.isPlaced at hP; split_ifs at hP with hO; exact hO
                have hEx : ∃ t ∈ P_old, i = midSlot t := ⟨⟨i.1 / 2, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hP := (Finset.mem_filter.mp hiPl).2; rwa [show i = midSlot ⟨i.1 / 2, by have := i.2; omega⟩ from Fin.ext (by dsimp [midSlot]; omega), Band3PathTemplateRes.isPlaced_midSlot] at hP⟩, Fin.ext (by dsimp [midSlot]; omega)⟩
                rwa [if_pos hEx] at hA
              · have hiNe : i ≠ i₀ := fun h => by
                  have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
                  rw [h, Band3PathTemplateRes.isPlaced_midSlot, hPlJ] at hF; cases hF
                have hiFree : i ∈ conFreeSlots r {j_mid} := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hi).2, fun t ht hEq => hiNe (hEq.trans (congrArg midSlot (Finset.mem_singleton.mp ht)))⟩
                have hA := hfAct i hiFree; unfold IsSlotActiveAt at hA
                have hNo : ¬ ∃ t ∈ P_old, i = midSlot t := by
                  rintro ⟨t, ht, rfl⟩; have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
                  rw [Band3PathTemplateRes.isPlaced_midSlot, (Finset.mem_filter.mp ht).2] at hF; cases hF
                rwa [if_neg hNo] at hA
            have hBase := conRes_Fnew_card_le q (by omega) hm hCcon st hConSame r j_mid hPlJ
              ⟨hPropC0.2.2.1, hPropC0.2.2.2⟩ hOpenLive (by cases r <;> exact hBdyLive)
            have hCardLe : (F_new.card : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hSubStd)
            have hPow : (2 : ℝ) ^ (D * (2 * M + 1)) ≤ (2 : ℝ) ^ (D * K_op) :=
              pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by dsimp [K_op, p]; omega))
            have hRest0 : 0 ≤ C_con * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * vSc0 :=
              mul_nonneg (mul_nonneg hCcon (mul_nonneg hnPos.le (Real.exp_pos _).le)) hVS0.le
            have hM := mul_le_mul_of_nonneg_right hPow hRest0
            dsimp only [C_Fpl]; simp only [mul_assoc] at hBase hM ⊢; exact le_trans hCardLe (le_trans hBase hM)
          rw [hSumEq]
          calc pickC0 * (F_new.card : ℝ)
              ≤ pickC0 * (C_Fpl * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀) * vSc0) := mul_le_mul_of_nonneg_left hFnewCard hPickNN
            _ = (pickC0 * ((n : ℝ) * concreteQSlCell hn M_dir RB2 j c₀)) * (C_Fpl * vSc0) := by ring
            _ ≤ ((2 * p.uMax / c_beta) * (1 / (n : ℝ))) * (C_Fpl * vSc0) := mul_le_mul_of_nonneg_right hPickScale (mul_nonneg hCFpl0 hVS0.le)
            _ = _ := by ring
        · -- Inactive cell `c₀ ∉ spec.A_cur j`: `∑ s, oneStepWeight s * |(F_cre j_mid s.1)| = 0`!
          have hZ : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * ((F_cre j_mid s.1).card : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            by_cases hE : (F_cre j_mid s.1).Nonempty
            · rcases hE with ⟨f, hf⟩
              have hCell : s.1 ∈ paperRefinedCellPts hn p.R0 M_dir c₀ := by
                rw [← (Finset.mem_filter.mp hf).2.2]
                exact band3RegionResPts_subset_cell hn p.R0 M_dir hm D₀ _ ((Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2.2.1 i₀ hi₀NP)
              by_cases hwO : s.1 ∈ st.openSet
              · have hW0 : oneStepWeight spec j st s = 0 := by
                  unfold oneStepWeight; rw [oneStepPickProb_eq_on_cell hn p.C0 p.uMax p.eta1 j st c₀ s.1 (Finset.mem_inter.mpr ⟨hwO, hCell⟩), if_neg hAct, zero_mul, zero_mul]
                rw [hW0, zero_mul]
              · have hW0 : oneStepWeight spec j st s = 0 := by
                  unfold oneStepWeight oneStepPickProb
                  have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
                    Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
                  rw [hP0, zero_mul, zero_mul]
                rw [hW0, zero_mul]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty, Nat.cast_zero, mul_zero]
          rw [hZ]
          exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hUmax0.le) hcBetaPos.le) hCFpl0) (div_nonneg zero_le_one hnPos.le)) hVS0.le
      have hPoldLe : (P_old.card : ℝ) ≤ (p.Mstk : ℝ) := by
        have hPL : r.pathLen ≤ p.Mstk := by cases r <;> dsimp [ConResIdx.pathLen, p] <;> omega
        exact_mod_cast le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact hPL)
      calc _ ≤ ∑ _j ∈ P_old, ((2 * p.uMax / c_beta) * C_Fpl * (1 / (n : ℝ)) * vSc0) := Finset.sum_le_sum hEachJ
        _ = (P_old.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have h0 : 0 ≤ (2 * p.uMax / c_beta) * C_Fpl * (1 / (n : ℝ)) * vSc0 :=
              mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hUmax0.le) hcBetaPos.le) hCFpl0) (div_nonneg zero_le_one hnPos.le)) hVS0.le
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hPoldLe h0
    calc (∑ s, oneStepWeight spec j st s * (X_cre s) ^ 2)
        ≤ ∑ s, oneStepWeight spec j st s * (((p.Mstk : ℝ) * C_pin * (1 / (RB2 : ℝ)) * vSc0) * X_cre s) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (oneStepWeight_nonneg spec j st s)
          rw [sq]; exact mul_le_mul_of_nonneg_right (hMax s).2 (hMax s).1
      _ = ((p.Mstk : ℝ) * C_pin * (1 / (RB2 : ℝ)) * vSc0) * (∑ s, oneStepWeight spec j st s * X_cre s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ((p.Mstk : ℝ) * C_pin * (1 / (RB2 : ℝ)) * vSc0) * (((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * (1 / (n : ℝ)) * vSc0) :=
          mul_le_mul_of_nonneg_left hExp (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCpin0) (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le)
      _ ≤ _ := by
          have hRate : (1 / (RB2 : ℝ)) * (1 / (n : ℝ)) ≤ Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by
            have hEq : (1 / (RB2 : ℝ)) * (1 / (n : ℝ)) = 1 / ((n : ℝ) * (RB2 : ℝ)) := by ring
            rw [hEq]; exact div_le_div_of_nonneg_right hLogGe1 (mul_nonneg hnPos.le hRB2Pos.le)
          have h0 : 0 ≤ ((p.Mstk : ℝ) * C_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * vSc0 ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCpin0)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hUmax0.le) hcBetaPos.le)) hCFpl0)) (sq_nonneg _)
          have hEqL : ((p.Mstk : ℝ) * C_pin * (1 / (RB2 : ℝ)) * vSc0) * (((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * (1 / (n : ℝ)) * vSc0) =
              (((p.Mstk : ℝ) * C_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * vSc0 ^ 2) * ((1 / (RB2 : ℝ)) * (1 / (n : ℝ))) := by ring
          have hEqR : ((p.Mstk : ℝ) * C_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 =
              (((p.Mstk : ℝ) * C_pin) * ((p.Mstk : ℝ) * (2 * p.uMax / c_beta) * C_Fpl) * vSc0 ^ 2) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) := by ring
          rw [hEqL, hEqR]; exact mul_le_mul_of_nonneg_left hRate h0
  -- Shared sum bound `∑ l, N_l l * R1_max ≤ K_op * D * R1_max * C_Fpl * vSc0`:
  have hSumNl : (∑ l : PaperBand1LineIdx n p.R0, N_l l) ≤ (K_op : ℝ) * (D : ℝ) * C_Fpl * vSc0 := by
    have hSwap : (∑ l : PaperBand1LineIdx n p.R0, N_l l) =
        ∑ f ∈ F_pl, ∑ l : PaperBand1LineIdx n p.R0, if ∃ i ∈ r.freeOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept then (1 : ℝ) else 0 := by
      have h1 : ∀ l : PaperBand1LineIdx n p.R0, N_l l =
          ∑ f ∈ F_pl, if ∃ i ∈ r.freeOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept then (1 : ℝ) else 0 := fun l => by
        dsimp only [N_l, F_b1]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [h1]; exact Finset.sum_comm
    rw [hSwap]
    calc _ ≤ ∑ _f ∈ F_pl, ((r.freeOpenSlots.card : ℝ) * (D : ℝ)) := by
          refine Finset.sum_le_sum fun f _ => ?_
          have hSub : (Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => ∃ i ∈ r.freeOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept) ⊆
              (r.freeOpenSlots ×ˢ (Finset.univ : Finset (PaperBand1DirIdx p.R0))).image fun id => band1LineOfPtDir id.2 (f id.1) := fun l hl => by
            rcases (Finset.mem_filter.mp hl).2 with ⟨i, hi, hfL⟩
            exact Finset.mem_image.mpr ⟨(i, l.dirIdx), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩,
              ((mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hfL).symm⟩
          have hC : ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => ∃ i ∈ r.freeOpenSlots, f i ∈ latticeLinePts l.dir l.toLatticeIntercept).card : ℝ) ≤
              (r.freeOpenSlots.card : ℝ) * (D : ℝ) := by
            have := le_trans (Finset.card_le_card hSub) Finset.card_image_le
            rw [Finset.card_product, Finset.card_univ] at this; exact_mod_cast this
          rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (F_pl.card : ℝ) * ((r.freeOpenSlots.card : ℝ) * (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_Fpl * vSc0) * ((K_op : ℝ) * (D : ℝ)) := mul_le_mul hFplCard (mul_le_mul_of_nonneg_right hOpLe (Nat.cast_nonneg D)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg D)) (mul_nonneg hCFpl0 hVS0.le)
      _ = _ := by ring
  -- (2) `E[X_b1r^2] ≤ (D * C_b1 / RB2 * vSc0) * E[X_b1r]`!
  have hQ2 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_b1r s) ^ 2) ≤
      ((D : ℝ) * C_b1) * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hMax : ∀ s, 0 ≤ X_b1r s ∧ X_b1r s ≤ (D : ℝ) * C_b1 * (1 / (RB2 : ℝ)) * vSc0 := fun s => by
      refine ⟨Finset.sum_nonneg fun l _ => by split_ifs <;> [exact (hNlLe l).1; exact le_rfl], ?_⟩
      have hSub : (Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l) ⊆
          (Finset.univ : Finset (PaperBand1DirIdx p.R0)).image fun d => band1LineOfPtDir d s.1 := fun l hl =>
        Finset.mem_image.mpr ⟨l.dirIdx, Finset.mem_univ _, ((mem_latticeLinePts_iff_eq_band1LineOfPtDir l s.1).mp (Finset.mem_filter.mp hl).2).symm⟩
      have hCard : ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l).card : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le (by rw [Finset.card_univ]))
      dsimp only [X_b1r]; rw [← Finset.sum_filter]
      calc _ ≤ ∑ _l ∈ Finset.univ.filter (fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l), (C_b1 * (1 / (RB2 : ℝ)) * vSc0) :=
            Finset.sum_le_sum fun l _ => (hNlLe l).2
        _ = ((Finset.univ.filter fun l : PaperBand1LineIdx n p.R0 => s.1 ∈ spec.linePts l).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have h0 : 0 ≤ C_b1 * (1 / (RB2 : ℝ)) * vSc0 := mul_nonneg (mul_nonneg hCb10 (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCard h0
    have hExp : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_b1r s) ≤
        ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
      have hSwap : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_b1r s) =
          ∑ l : PaperBand1LineIdx n p.R0, N_l l * (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ spec.linePts l then oneStepWeight spec j st s else 0) := by
        dsimp only [X_b1r]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      rw [hSwap]
      have hEach : ∀ l : PaperBand1LineIdx n p.R0,
          N_l l * (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ spec.linePts l then oneStepWeight spec j st s else 0) ≤
          N_l l * R1_max := fun l => by
        by_cases hNE : (F_b1 l).Nonempty
        · rcases hNE with ⟨f, hf⟩; rcases Finset.mem_filter.mp hf with ⟨hfPl, i, hi, hfL⟩
          have hlEq : l = band1LineOfPtDir l.dirIdx (f i) := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l (f i)).mp hfL
          have hLt2 : (st.lineState l).1 < 2 := by rw [hlEq]; exact open_site_band1Line_lt_two spec (fun _ => rfl) st hInv1 ((Finset.mem_filter.mp hfPl).2.2 i hi) l.dirIdx
          rw [oneStepWeight_realHit]
          exact mul_le_mul_of_nonneg_left (le_trans (hSlackAll l hLt2) (hR1Le l)) (hNlLe l).1
        · have h0 : N_l l = 0 := by dsimp [N_l]; rw [Finset.not_nonempty_iff_eq_empty.mp hNE, Finset.card_empty, Nat.cast_zero]
          rw [h0, zero_mul, zero_mul]
      calc _ ≤ ∑ l : PaperBand1LineIdx n p.R0, N_l l * R1_max := Finset.sum_le_sum fun l _ => hEach l
        _ = (∑ l, N_l l) * R1_max := by rw [Finset.sum_mul]
        _ ≤ ((K_op : ℝ) * (D : ℝ) * C_Fpl * vSc0) * (C_rate * (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul hSumNl hRatesLe.1 hR1NN (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) (Nat.cast_nonneg D)) hCFpl0) hVS0.le)
        _ = _ := by ring
    calc _ ≤ ∑ s, oneStepWeight spec j st s * (((D : ℝ) * C_b1 * (1 / (RB2 : ℝ)) * vSc0) * X_b1r s) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (oneStepWeight_nonneg spec j st s)
          rw [sq]; exact mul_le_mul_of_nonneg_right (hMax s).2 (hMax s).1
      _ = ((D : ℝ) * C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (∑ s, oneStepWeight spec j st s * X_b1r s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ((D : ℝ) * C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) :=
          mul_le_mul_of_nonneg_left hExp (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg D) hCb10) (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le)
      _ = _ := by ring
  -- (3) `E[X_b1v^2] ≤ M_b1 * E[X_b1v] + E[X_b1v]^2` via `weighted_bern_secondMoment_le`!
  have hQ3 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_b1v s) ^ 2) ≤
      (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2) *
        (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hMarg : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_b1v s) ^ 2) =
        ∑ v : PaperBand1LineIdx n p.R0 → Bool, bernWeight (pVirtOfState spec j st) v * (∑ l, if v l = true then N_l l else 0) ^ 2 :=
      sum_oneStepWeight_virt spec j st hNonempty (fun v => (∑ l, if v l = true then N_l l else 0) ^ 2)
    rw [hMarg]
    have hSM := weighted_bern_secondMoment_le (pVirtOfState spec j st) N_l
      (fun l => (pVirtOfState_bounds spec j st l).1) hNlLe
    have hE : (∑ l : PaperBand1LineIdx n p.R0, N_l l * pVirtOfState spec j st l) ≤
        ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
      calc _ ≤ ∑ l, N_l l * R1_max := Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (le_trans (pVirtOfState_le_targetRate spec j st l (band1BlockTargetRate_nonneg _ _ _ _ _)) (hR1Le l)) (hNlLe l).1
        _ = (∑ l, N_l l) * R1_max := by rw [Finset.sum_mul]
        _ ≤ ((K_op : ℝ) * (D : ℝ) * C_Fpl * vSc0) * (C_rate * (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul hSumNl hRatesLe.1 hR1NN (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) (Nat.cast_nonneg D)) hCFpl0) hVS0.le)
        _ = _ := by ring
    have hE0 : 0 ≤ ∑ l, N_l l * pVirtOfState spec j st l := Finset.sum_nonneg fun l _ =>
      mul_nonneg (hNlLe l).1 (pVirtOfState_bounds spec j st l).1
    have hSq : (∑ l, N_l l * pVirtOfState spec j st l) ^ 2 ≤
        ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2 * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
      have h1 := pow_le_pow_left₀ hE0 hE 2
      have hRateSq : (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by
        rw [sq]; calc (Real.log (n : ℝ) / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ))
            ≤ (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ)) := mul_le_mul_of_nonneg_left hLogNRB2 (div_nonneg hLogNN hnPos.le)
          _ = Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by ring
      have hSqEq : (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) ^ 2 =
          (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by ring
      calc _ ≤ (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by rw [← hSqEq]; exact h1
        _ ≤ (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hRateSq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = _ := by ring
    have hLin : (C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (∑ l, N_l l * pVirtOfState spec j st l) ≤
        (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl)) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hE (mul_nonneg (mul_nonneg hCb10 (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le)
      have hEqR : (C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) =
          (C_b1 * ((K_op : ℝ) * (D : ℝ) * C_rate * C_Fpl)) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by ring
      rw [hEqR] at h1; exact h1
    rw [add_mul, add_mul]; linarith
  -- (4) `E[X_gb^2] ≤ (C_gb / RB2 * vSc0) * E[X_gb]`!
  have hQ4 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_gb s) ^ 2) ≤
      C_gb * ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hMax : ∀ s, s.1 ∈ st.openSet → 0 ≤ X_gb s ∧ X_gb s ≤ C_gb * (1 / (RB2 : ℝ)) * vSc0 := fun s hwO => by
      dsimp only [X_gb]
      by_cases hNR1 : ¬ conResRetired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2)
      · rw [if_pos hNR1]; refine ⟨Nat.cast_nonneg _, ?_⟩
        have hNotRetIns : match r with
            | .tier0 v0 z _ => v0 ∉ insert s.1 st.placed ∧ z ∉ insert s.1 st.placed
            | .tier1 L₁ z _ => (insert s.1 st.placed ∩ bdyLinePts L₁).card < 2 ∧ z ∉ insert s.1 st.placed
            | .tier2 L₁ L₂ _ => (insert s.1 st.placed ∩ bdyLinePts L₁).card < 2 ∧ (insert s.1 st.placed ∩ bdyLinePts L₂).card < 2 :=
          by have hB := (conRes_bdyLive_of_not_retired r (j + 1) (stepFromCoins spec.linePts st s.1 s.2.1 s.2.2) hNR1).2; cases r <;> simpa [stepFromCoins] using hB
        have hGB := conRes_geomBlocked_card_le hn8 hR0 hRB2 hRB2LeR hRLeN hm hmRB2LeN hRB2Bound hRbdyLo hRbdyHi
          hMLo hMHi hCstk1 hCcon hj.le (pref := pathPrefix ω ⟨j, Nat.lt_succ_of_le hj.le⟩)
          hInvSt hDisj hHS hStk1 hPreExt hNotHaz hConSame hQSlLo hMomMicro hMomBdy hLogRB2 r hNotRetJ hwO (by cases r <;> exact hNotRetIns)
        have hCwM : C_w ^ M ≤ C_w ^ p.Mstk := pow_le_pow_right₀ (le_trans (by norm_num) (le_max_left _ _)) hMHi
        have hSameLe : (2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) ≤ C_same :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left D (by (try dsimp [K_op, p] at *); omega))) hCcon)
            (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24) hMHi])
            (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one)
            (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
        have hBdyGb1 : 0 ≤ C_bdy + C_gbT + 1 := add_nonneg (add_nonneg hCbdy0 hCgbT0) zero_le_one
        have hTotLe : 2000000 * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) + (C_bdy + C_gbT + 1) * C_w ^ M) ≤ C_tot :=
          mul_le_mul_of_nonneg_left (add_le_add hSameLe (mul_le_mul_of_nonneg_left hCwM hBdyGb1)) (by norm_num)
        have hM2Le : ((M + 2 : ℕ) : ℝ) * (40000 * C_w ^ M) ≤ ((p.Mstk + 2 : ℕ) : ℝ) * (40000 * C_w ^ p.Mstk) :=
          mul_le_mul (by exact_mod_cast Nat.add_le_add_right hMHi 2) (mul_le_mul_of_nonneg_left hCwM (by norm_num))
            (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)) (Nat.cast_nonneg _)
        have hRHS0 : 0 ≤ 2000000 * ((2 : ℝ) ^ (D * (2 * M + 1)) * C_con * (600 * (24 : ℝ) ^ M + 1) + (C_bdy + C_gbT + 1) * C_w ^ M) +
            ((M + 2 : ℕ) : ℝ) * (40000 * C_w ^ M) :=
          add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hCcon)
            (add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) zero_le_one))
            (mul_nonneg hBdyGb1 (pow_nonneg hCw0 _)))) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hCw0 _)))
        refine le_trans hGB (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hOpLe (add_le_add hTotLe hM2Le)
          hRHS0 (Nat.cast_nonneg K_op)) (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le)
      · rw [if_neg hNR1]; exact ⟨le_rfl, mul_nonneg (mul_nonneg hCgb0 (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le⟩
    have hExp : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_gb s) ≤
        ((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
      have hDrop : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * X_gb s) ≤
          ∑ f ∈ F_pl, ∑ i ∈ r.freeOpenSlots,
            ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              if s.1 ∈ st.openSet ∩ geometricBlocked st.placed (f i) then oneStepWeight spec j st s else 0 := by
        have hPt : ∀ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
            oneStepWeight spec j st s * X_gb s ≤
            ∑ f ∈ F_pl, ∑ i ∈ r.freeOpenSlots, if s.1 ∈ st.openSet ∩ geometricBlocked st.placed (f i) then oneStepWeight spec j st s else 0 := fun s => by
          by_cases hwO : s.1 ∈ st.openSet
          · have h1 : X_gb s ≤ ∑ f ∈ F_pl, ∑ i ∈ r.freeOpenSlots, if s.1 ∈ st.openSet ∩ geometricBlocked st.placed (f i) then (1 : ℝ) else 0 := by
              have hLeCard : X_gb s ≤ ((F_gb s.1).card : ℝ) := by dsimp only [X_gb]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
              refine le_trans hLeCard ?_
              have hC : (∑ f ∈ F_pl, if ∃ i ∈ r.freeOpenSlots, f i ∈ geometricBlocked st.placed s.1 then (1 : ℝ) else 0) = ((F_gb s.1).card : ℝ) := by
                dsimp only [F_gb]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [← hC]
              refine Finset.sum_le_sum fun f _ => ?_
              split_ifs with hEx
              · rcases hEx with ⟨i, hi, hGB⟩
                have hSym : s.1 ∈ geometricBlocked st.placed (f i) := by
                  rcases (Finset.mem_filter.mp hGB).2 with hEq | ⟨p₀, hpPl, hCol⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hEq.symm⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
                refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) hi)
                rw [if_pos (Finset.mem_inter.mpr ⟨hwO, hSym⟩)]
              · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            have hM := mul_le_mul_of_nonneg_left h1 (oneStepWeight_nonneg spec j st s)
            rw [Finset.mul_sum] at hM; refine le_trans hM (le_of_eq (Finset.sum_congr rfl fun f _ => ?_))
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          · have hWZ : oneStepWeight spec j st s = 0 := by
              unfold oneStepWeight oneStepPickProb
              have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
              rw [hP0, zero_mul, zero_mul]
            simp [hWZ]
        calc _ ≤ ∑ s, ∑ f ∈ F_pl, ∑ i ∈ r.freeOpenSlots, if s.1 ∈ st.openSet ∩ geometricBlocked st.placed (f i) then oneStepWeight spec j st s else 0 :=
              Finset.sum_le_sum fun s _ => hPt s
          _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
      have hHitGB : ∀ u ∈ st.openSet,
          (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), if s.1 ∈ st.openSet ∩ geometricBlocked st.placed u then oneStepWeight spec j st s else 0) ≤
          H_sl_max + (D : ℝ) * R1_max := fun u huO => by
        have hSub : st.openSet ∩ geometricBlocked st.placed u ⊆
            band23KillerSet spec st u ∪ (Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d => spec.linePts (band1LineOfPtDir d u) := fun w hw => by
          rcases Finset.mem_inter.mp hw with ⟨hwO', hwGB⟩
          by_cases hB2 : w ∈ band2KillerSet spec st u
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hB2)
          · by_cases hB1 : ∃ l ∈ band1CloseSet spec st u, w ∈ spec.linePts l
            · rcases hB1 with ⟨l, hlC, hwL⟩
              have huL : u ∈ spec.linePts l := (Finset.mem_filter.mp hlC).2.2
              have hlEq : l = band1LineOfPtDir l.dirIdx u := (mem_latticeLinePts_iff_eq_band1LineOfPtDir l u).mp huL
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l.dirIdx, Finset.mem_univ _, hlEq ▸ hwL⟩)
            · push Not at hB1
              have hSym : u ∈ geometricBlocked st.placed w := by
                rcases (Finset.mem_filter.mp hwGB).2 with hEq | ⟨p₀, hpPl, hCol⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hEq.symm⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨p₀, hpPl, (collinear_symm_123 hCol).2.1⟩⟩
              exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_band3KillerSet_iff spec st u w).mpr ⟨hwO', hSym, hB2, hB1⟩))
        have hAdd : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
              if s.1 ∈ st.openSet ∩ geometricBlocked st.placed u then oneStepWeight spec j st s else 0) ≤
            realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u) +
            realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
              ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d => spec.linePts (band1LineOfPtDir d u)) := by
          rw [← oneStepWeight_realHit, ← oneStepWeight_realHit, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun s _ => ?_
          have hNN := oneStepWeight_nonneg spec j st s
          by_cases hs : s.1 ∈ st.openSet ∩ geometricBlocked st.placed u
          · rw [if_pos hs]
            rcases Finset.mem_union.mp (hSub hs) with hA | hB
            · rw [if_pos hA]; split_ifs <;> linarith
            · rw [if_pos hB]; split_ifs <;> linarith
          · rw [if_neg hs]; split_ifs <;> linarith
        have hK : realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c) (band23KillerSet spec st u) ≤ H_sl_max := by
          rw [realHitProb_band23KillerSet_eq]; exact (hSlAll u huO).1
        have hB1 : realHitProb (spec.A_cur j) (spec.pCell j) (fun c => st.openSet ∩ spec.cellPts c)
            ((Finset.univ : Finset (PaperBand1DirIdx p.R0)).biUnion fun d => spec.linePts (band1LineOfPtDir d u)) ≤
            (D : ℝ) * R1_max := by
          rw [← oneStepWeight_realHit]
          calc _ ≤ ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), ∑ d : PaperBand1DirIdx p.R0,
                  if s.1 ∈ spec.linePts (band1LineOfPtDir d u) then oneStepWeight spec j st s else 0 := by
                refine Finset.sum_le_sum fun s _ => ?_
                split_ifs with hIn
                · rcases Finset.mem_biUnion.mp hIn with ⟨d, _, hd⟩
                  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> [exact oneStepWeight_nonneg spec j st s; exact le_rfl]) (Finset.mem_univ d))
                  rw [if_pos hd]
                · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact oneStepWeight_nonneg spec j st s; exact le_rfl]
            _ = ∑ d : PaperBand1DirIdx p.R0, ∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0),
                  if s.1 ∈ spec.linePts (band1LineOfPtDir d u) then oneStepWeight spec j st s else 0 := Finset.sum_comm
            _ ≤ ∑ _d : PaperBand1DirIdx p.R0, R1_max := Finset.sum_le_sum fun d _ => by
                rw [oneStepWeight_realHit]
                exact le_trans (hSlackAll _ (open_site_band1Line_lt_two spec (fun _ => rfl) st hInv1 huO d)) (hR1Le _)
            _ = (D : ℝ) * R1_max := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith
      calc _ ≤ ∑ f ∈ F_pl, ∑ _i ∈ r.freeOpenSlots, (H_sl_max + (D : ℝ) * R1_max) :=
            le_trans hDrop (Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun i hi => hHitGB (f i) ((Finset.mem_filter.mp hf).2.2 i hi))
        _ = (F_pl.card : ℝ) * ((r.freeOpenSlots.card : ℝ) * (H_sl_max + (D : ℝ) * R1_max)) := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_Fpl * vSc0) * ((K_op : ℝ) * (((D : ℝ) + 1) * C_rate * (Real.log (n : ℝ) / (n : ℝ)))) := by
            have hHR0 : 0 ≤ H_sl_max + (D : ℝ) * R1_max := add_nonneg hHslNN (mul_nonneg (Nat.cast_nonneg D) hR1NN)
            refine mul_le_mul hFplCard (mul_le_mul hOpLe ?_ hHR0 (Nat.cast_nonneg K_op)) (mul_nonneg (Nat.cast_nonneg _) hHR0) (mul_nonneg hCFpl0 hVS0.le)
            have h1 := mul_le_mul_of_nonneg_left hRatesLe.1 (Nat.cast_nonneg D)
            have hD : ((D : ℝ) + 1) * C_rate * (Real.log (n : ℝ) / (n : ℝ)) =
                (D : ℝ) * (C_rate * (Real.log (n : ℝ) / (n : ℝ))) + C_rate * (Real.log (n : ℝ) / (n : ℝ)) := by ring
            linarith [h1, hRatesLe.2.1, hD]
        _ = _ := by ring
    calc _ ≤ ∑ s, oneStepWeight spec j st s * ((C_gb * (1 / (RB2 : ℝ)) * vSc0) * X_gb s) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases hwO : s.1 ∈ st.openSet
          · refine mul_le_mul_of_nonneg_left ?_ (oneStepWeight_nonneg spec j st s)
            rw [sq]; exact mul_le_mul_of_nonneg_right (hMax s hwO).2 (hMax s hwO).1
          · have hWZ : oneStepWeight spec j st s = 0 := by
              unfold oneStepWeight oneStepPickProb
              have hP0 : (∑ c ∈ spec.A_cur j, if s.1 ∈ st.openSet ∩ spec.cellPts c then spec.pCell j c / ((st.openSet ∩ spec.cellPts c).card : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun c _ => if_neg fun h => hwO (Finset.mem_inter.mp h).1
              rw [hP0, zero_mul, zero_mul]
            simp [hWZ]
      _ = (C_gb * (1 / (RB2 : ℝ)) * vSc0) * (∑ s, oneStepWeight spec j st s * X_gb s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ (C_gb * (1 / (RB2 : ℝ)) * vSc0) * (((K_op : ℝ) * ((D : ℝ) + 1) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) :=
          mul_le_mul_of_nonneg_left hExp (mul_nonneg (mul_nonneg hCgb0 (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le)
      _ = _ := by ring
  -- (5) `E[X_th^2] ≤ M_th * E[X_th] + E[X_th]^2` via `weighted_bern_secondMoment_le`!
  have hQ5 : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_th s) ^ 2) ≤
      (C_b1 * ((K_op : ℝ) * C_rate * C_Fpl) + ((K_op : ℝ) * C_rate * C_Fpl) ^ 2) *
        (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hMarg : (∑ s : OneStepOutcome n (PaperBand1LineIdx n p.R0), oneStepWeight spec j st s * (X_th s) ^ 2) =
        ∑ t : (Fin n × Fin n) → Bool, bernWeight (pThinOfState spec j st) t * (∑ u, if t u = true then N_u u else 0) ^ 2 :=
      sum_oneStepWeight_thin spec j st hNonempty (fun t => (∑ u, if t u = true then N_u u else 0) ^ 2)
    rw [hMarg]
    have hSM := weighted_bern_secondMoment_le (pThinOfState spec j st) N_u
      (fun u => (pThinOfState_bounds spec j st u).1) hNuLe
    have hSumNu : (∑ u : Fin n × Fin n, N_u u) ≤ (K_op : ℝ) * C_Fpl * vSc0 := by
      have hSwap : (∑ u : Fin n × Fin n, N_u u) = ∑ f ∈ F_pl, ∑ u : Fin n × Fin n, if ∃ i ∈ r.freeOpenSlots, f i = u then (1 : ℝ) else 0 := by
        have h1 : ∀ u : Fin n × Fin n, N_u u = ∑ f ∈ F_pl, if ∃ i ∈ r.freeOpenSlots, f i = u then (1 : ℝ) else 0 := fun u => by
          dsimp only [N_u]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp_rw [h1]; exact Finset.sum_comm
      rw [hSwap]
      calc _ ≤ ∑ _f ∈ F_pl, (r.freeOpenSlots.card : ℝ) := by
            refine Finset.sum_le_sum fun f _ => ?_
            have hSub : (Finset.univ.filter fun u => ∃ i ∈ r.freeOpenSlots, f i = u) ⊆ r.freeOpenSlots.image f := fun u hu => by
              rcases (Finset.mem_filter.mp hu).2 with ⟨i, hi, rfl⟩; exact Finset.mem_image_of_mem f hi
            have hC : ((Finset.univ.filter fun u => ∃ i ∈ r.freeOpenSlots, f i = u).card : ℝ) ≤ (r.freeOpenSlots.card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_le_card hSub) Finset.card_image_le
            rwa [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (F_pl.card : ℝ) * (r.freeOpenSlots.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_Fpl * vSc0) * (K_op : ℝ) := mul_le_mul hFplCard hOpLe (Nat.cast_nonneg _) (mul_nonneg hCFpl0 hVS0.le)
        _ = _ := by ring
    have hE : (∑ u : Fin n × Fin n, N_u u * pThinOfState spec j st u) ≤ ((K_op : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0 := by
      calc _ ≤ ∑ u, N_u u * P_thin_max := Finset.sum_le_sum fun u _ => by
              by_cases hu : u ∈ st.openSet
              · exact mul_le_mul_of_nonneg_left (hSlAll u hu).2 (hNuLe u).1
              · have h0 : N_u u = 0 := by dsimp [N_u]; rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro f hf ⟨i, hi, rfl⟩; exact hu ((Finset.mem_filter.mp hf).2.2 i hi)
                rw [h0, zero_mul, zero_mul]
        _ = (∑ u, N_u u) * P_thin_max := by rw [Finset.sum_mul]
        _ ≤ ((K_op : ℝ) * C_Fpl * vSc0) * (C_rate * (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul hSumNu hRatesLe.2.2 hPthinNN (mul_nonneg (mul_nonneg (Nat.cast_nonneg K_op) hCFpl0) hVS0.le)
        _ = _ := by ring
    have hE0 : 0 ≤ ∑ u, N_u u * pThinOfState spec j st u := Finset.sum_nonneg fun u _ =>
      mul_nonneg (hNuLe u).1 (pThinOfState_bounds spec j st u).1
    have hSq : (∑ u, N_u u * pThinOfState spec j st u) ^ 2 ≤ ((K_op : ℝ) * C_rate * C_Fpl) ^ 2 * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
      have h1 := pow_le_pow_left₀ hE0 hE 2
      have hRateSq : (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by
        rw [sq]; calc (Real.log (n : ℝ) / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ))
            ≤ (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ)) := mul_le_mul_of_nonneg_left hLogNRB2 (div_nonneg hLogNN hnPos.le)
          _ = Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by ring
      have hSqEq : (((K_op : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) ^ 2 =
          (((K_op : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by ring
      calc _ ≤ (((K_op : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by rw [← hSqEq]; exact h1
        _ ≤ (((K_op : ℝ) * C_rate * C_Fpl) ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hRateSq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = _ := by ring
    have hLin : (C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (∑ u, N_u u * pThinOfState spec j st u) ≤
        (C_b1 * ((K_op : ℝ) * C_rate * C_Fpl)) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hE (mul_nonneg (mul_nonneg hCb10 (div_nonneg zero_le_one hRB2Pos.le)) hVS0.le)
      have hEqR : (C_b1 * (1 / (RB2 : ℝ)) * vSc0) * (((K_op : ℝ) * C_rate * C_Fpl) * (Real.log (n : ℝ) / (n : ℝ)) * vSc0) =
          (C_b1 * ((K_op : ℝ) * C_rate * C_Fpl)) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by ring
      rw [hEqR] at h1; exact h1
    rw [add_mul, add_mul]; linarith
  -- (6) `X_det^2 ≤ C_det^2 * (ln n / (n * RB2)) * vSc0^2`!
  have hQ6 : X_det ^ 2 ≤ C_det ^ 2 * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hRateSq : (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by
      rw [sq]; calc (Real.log (n : ℝ) / (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ))
          ≤ (Real.log (n : ℝ) / (n : ℝ)) * (1 / (RB2 : ℝ)) := mul_le_mul_of_nonneg_left hLogNRB2 (div_nonneg hLogNN hnPos.le)
        _ = Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ)) := by ring
    have hEq : X_det ^ 2 = (C_det ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by dsimp [X_det]; ring
    rw [hEq]
    calc _ ≤ (C_det ^ 2 * vSc0 ^ 2) * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hRateSq (mul_nonneg (sq_nonneg C_det) (sq_nonneg vSc0))
      _ = _ := by ring
  -- Combine all 6 pieces and replace `vSc0^2 ≤ vSc(k')^2`!
  have hAtJ : μ.condExp ℱ j (fun ω' => (liftPrefixProc Z () (j + 1) ω' - liftPrefixProc Z () j ω') ^ 2) ω ≤
      C_Q * (Real.log (n : ℝ) / ((n : ℝ) * (RB2 : ℝ))) * vSc0 ^ 2 := by
    have hDist6 : ∀ a1 a2 a3 a4 a5 a6 r v : ℝ,
        6 * (a1 + a2 + a3 + a4 + a5 + a6) * r * v =
        6 * (a1 * r * v + a2 * r * v + a3 * r * v + a4 * r * v + a5 * r * v + a6 * r * v) :=
      fun _ _ _ _ _ _ _ _ => by ring
    dsimp only [C_Q]; rw [hDist6]; linarith [hCondSq, hSumSq, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6]
  exact le_trans hAtJ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hVS0.le hAnti 2)
    (mul_nonneg hCQ0 (div_nonneg hLogNN (mul_nonneg hnPos.le hRB2Pos.le))))

end NoThreeInLine.Closure
