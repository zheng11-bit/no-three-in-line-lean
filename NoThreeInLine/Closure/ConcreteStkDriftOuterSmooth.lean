import NoThreeInLine.Closure.ConcreteStkDriftOuterBasics

set_option maxRecDepth 262144
set_option linter.constructorNameAsVariable false

namespace NoThreeInLine.Closure

open scoped BigOperators
open Classical Filter Topology
open NoThreeInLine NoThreeInLine.Continuum NoThreeInLine.Geometry NoThreeInLine.Process
open NoThreeInLine.Prob NoThreeInLine.Prob.FinProbSpace NoThreeInLine.Analytic NoThreeInLine.DEM

/-! #### 5d-2b. Outer-Leaf (`r.pathLen = p.Mstk`) Lemma 6.6 `P₁₈` Factorization & Smoothness -/

/-- Helper: for any `v : Fin n × Fin n` and `1 ≤ R0`, at most `(D + 1) * n` grid points `u`
    satisfy `bdyLineHeight (u, v) ≤ R0`. -/
private lemma card_bdyLineHeight_le_R0_le {n R0 : ℕ} (hn : 1 ≤ n) (hR0 : 1 ≤ R0)
    (v : Fin n × Fin n) :
    (((Finset.univ : Finset (Fin n × Fin n)).filter fun u => bdyLineHeight (u, v) ≤ R0).card : ℝ) ≤
      ((Fintype.card (PaperBand1DirIdx R0) : ℝ) + 1) * (n : ℝ) := by
  have hSub : (Finset.univ.filter fun u : Fin n × Fin n => bdyLineHeight (u, v) ≤ R0) ⊆
      insert v ((Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
        latticeLinePts d.1 (band1LineOfPtDir d v).toLatticeIntercept) := by
    intro u hu
    by_cases huv : u = v
    · exact Finset.mem_insert.mpr (Or.inl huv)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ?_))
      have hLe : bdyLineHeight (v, u) ≤ R0 := by rw [bdyLineHeight_symm]; exact (Finset.mem_filter.mp hu).2
      obtain ⟨d, hd⟩ := exists_band1Dir_of_bdyLineHeight_le hR0 (Ne.symm huv) hLe
      exact ⟨d, Finset.mem_univ d, hd⟩
  have hCardNat : ((Finset.univ.filter fun u : Fin n × Fin n => bdyLineHeight (u, v) ≤ R0).card) ≤
      1 + Fintype.card (PaperBand1DirIdx R0) * n := by
    calc _ ≤ (insert v ((Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
              latticeLinePts d.1 (band1LineOfPtDir d v).toLatticeIntercept)).card := Finset.card_le_card hSub
      _ ≤ 1 + ((Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d =>
              latticeLinePts d.1 (band1LineOfPtDir d v).toLatticeIntercept).card := by
            have := Finset.card_insert_le v ((Finset.univ : Finset (PaperBand1DirIdx R0)).biUnion fun d => latticeLinePts d.1 (band1LineOfPtDir d v).toLatticeIntercept); omega
      _ ≤ 1 + ∑ d : PaperBand1DirIdx R0, (latticeLinePts d.1 (band1LineOfPtDir d v).toLatticeIntercept).card :=
            Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ _d : PaperBand1DirIdx R0, n :=
            Nat.add_le_add_left (Finset.sum_le_sum fun d _ => card_latticeLinePts_le_n (paperBand1DirIdx_ne_zero d) _) 1
      _ = 1 + Fintype.card (PaperBand1DirIdx R0) * n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hNatR : (1 + Fintype.card (PaperBand1DirIdx R0) * n : ℕ) ≤ (Fintype.card (PaperBand1DirIdx R0) + 1) * n := by
    have : 1 ≤ n := hn; nlinarith
  exact_mod_cast le_trans hCardNat hNatR

/-- Helper: counting unconstrained `k`-triple Band-3 walks starting at fixed root `a` (`≤ (24 n² ln n)^k`). -/
private lemma card_band3_walk_from_le {n RB2 k : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    (a : Fin n × Fin n) :
    (((Finset.univ : Finset (Fin (2 * k + 1) → Fin n × Fin n)).filter fun f =>
        f ⟨0, by omega⟩ = a ∧
        ∀ t : Fin k,
          f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 1, by omega⟩ ∧
          f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
          f ⟨2 * t.1 + 1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
          Collinear (toZ (f ⟨2 * t.1, by omega⟩)) (toZ (f ⟨2 * t.1 + 1, by omega⟩))
            (toZ (f ⟨2 * t.1 + 2, by omega⟩)) ∧
          RB2 < bdyLineHeight (f ⟨2 * t.1, by omega⟩, f ⟨2 * t.1 + 2, by omega⟩)).card : ℝ) ≤
      (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ k := by
  induction k with
  | zero =>
    have hSub : (Finset.univ.filter fun f : Fin 1 → Fin n × Fin n => f ⟨0, by omega⟩ = a ∧ ∀ t : Fin 0,
        f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 1, by omega⟩ ∧ f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
        f ⟨2 * t.1 + 1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
        Collinear (toZ (f ⟨2 * t.1, by omega⟩)) (toZ (f ⟨2 * t.1 + 1, by omega⟩)) (toZ (f ⟨2 * t.1 + 2, by omega⟩)) ∧
        RB2 < bdyLineHeight (f ⟨2 * t.1, by omega⟩, f ⟨2 * t.1 + 2, by omega⟩)) ⊆ {fun _ => a} := by
      intro f hf; rw [Finset.mem_singleton]; funext i
      rw [show i = ⟨0, by omega⟩ from Fin.ext (by omega)]; exact (Finset.mem_filter.mp hf).2.1
    rw [pow_zero]; exact_mod_cast le_trans (Finset.card_le_card hSub) (by simp)
  | succ k ih =>
    let W := (Finset.univ : Finset (Fin (2 * (k + 1) + 1) → Fin n × Fin n)).filter fun f =>
      f ⟨0, by omega⟩ = a ∧
      ∀ t : Fin (k + 1),
        f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 1, by omega⟩ ∧
        f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
        f ⟨2 * t.1 + 1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
        Collinear (toZ (f ⟨2 * t.1, by omega⟩)) (toZ (f ⟨2 * t.1 + 1, by omega⟩))
          (toZ (f ⟨2 * t.1 + 2, by omega⟩)) ∧
        RB2 < bdyLineHeight (f ⟨2 * t.1, by omega⟩, f ⟨2 * t.1 + 2, by omega⟩)
    let W_pre := (Finset.univ : Finset (Fin (2 * k + 1) → Fin n × Fin n)).filter fun g =>
      g ⟨0, by omega⟩ = a ∧
      ∀ t : Fin k,
        g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 1, by omega⟩ ∧
        g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
        g ⟨2 * t.1 + 1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
        Collinear (toZ (g ⟨2 * t.1, by omega⟩)) (toZ (g ⟨2 * t.1 + 1, by omega⟩))
          (toZ (g ⟨2 * t.1 + 2, by omega⟩)) ∧
        RB2 < bdyLineHeight (g ⟨2 * t.1, by omega⟩, g ⟨2 * t.1 + 2, by omega⟩)
    let proj : (Fin (2 * (k + 1) + 1) → Fin n × Fin n) → (Fin (2 * k + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1, by omega⟩
    have hMaps : ∀ f ∈ W, proj f ∈ W_pre := fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨h0, hT⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun t => hT ⟨t.1, by omega⟩⟩
    have hFib : ∀ g ∈ W_pre, ((W.filter fun f => proj f = g).card : ℝ) ≤ 24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := fun g _ => by
      set u := g ⟨2 * k, by omega⟩
      have hInj : Set.InjOn (fun f : Fin (2 * (k + 1) + 1) → Fin n × Fin n => (f ⟨2 * k + 1, by omega⟩, f ⟨2 * k + 2, by omega⟩))
          (W.filter fun f => proj f = g : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
        have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
        funext i
        by_cases hi : i.1 < 2 * k + 1
        · have h1 := congrFun hP1 ⟨i.1, hi⟩; have h2 := congrFun hP2 ⟨i.1, hi⟩; exact h1.trans h2.symm
        · rcases (by have := i.2; omega : i.1 = 2 * k + 1 ∨ i.1 = 2 * k + 2) with h1 | h2
          · rw [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext h1]; exact congrArg Prod.fst hEq
          · rw [show i = ⟨2 * k + 2, by omega⟩ from Fin.ext h2]; exact congrArg Prod.snd hEq
      have hImg : (W.filter fun f => proj f = g).image (fun f => (f ⟨2 * k + 1, by omega⟩, f ⟨2 * k + 2, by omega⟩)) ⊆
          (Finset.univ ×ˢ Finset.univ).filter fun pr =>
            pr.1 ≠ u ∧ pr.2 ≠ u ∧ pr.1 ≠ pr.2 ∧
            Collinear (toZ u) (toZ pr.1) (toZ pr.2) ∧
            RB2 < rInfVec (primVec ((pr.2.1.1 : ℤ) - (u.1.1 : ℤ), (pr.2.2.1 : ℤ) - (u.2.1 : ℤ))) := by
        intro pr hpr; rcases Finset.mem_image.mp hpr with ⟨f, hf, rfl⟩
        rcases Finset.mem_filter.mp hf with ⟨hfW, hfP⟩
        have huEq : f ⟨2 * k, by omega⟩ = u := congrFun hfP ⟨2 * k, by omega⟩
        have hTk := (Finset.mem_filter.mp hfW).2.2 ⟨k, by omega⟩
        rw [huEq] at hTk
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hTk.1.symm, hTk.2.1.symm, hTk.2.2.1, hTk.2.2.2.1, hTk.2.2.2.2⟩
      have hB := band3CollinearPairs_le_24_sq_log hn3 hRB2 u Finset.univ Finset.univ
      have hEqCard : ((W.filter fun f => proj f = g).card : ℝ) ≤ (band3CollinearPairs RB2 u Finset.univ Finset.univ : ℝ) := by
        rw [← Finset.card_image_of_injOn hInj]; unfold band3CollinearPairs
        have hSub2 : ((Finset.univ ×ˢ Finset.univ).filter fun pr : (Fin n × Fin n) × (Fin n × Fin n) =>
              pr.1 ≠ u ∧ pr.2 ≠ u ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ u) (toZ pr.1) (toZ pr.2) ∧
              RB2 < rInfVec (primVec ((pr.2.1.1 : ℤ) - (u.1.1 : ℤ), (pr.2.2.1 : ℤ) - (u.2.1 : ℤ)))) ⊆
            (Finset.univ ×ˢ Finset.univ).filter fun pr : (Fin n × Fin n) × (Fin n × Fin n) =>
              u ≠ pr.1 ∧ u ≠ pr.2 ∧ pr.1 ≠ pr.2 ∧ Collinear (toZ u) (toZ pr.1) (toZ pr.2) ∧
              RB2 < rInfVec (primVec ((pr.1.1 : ℤ) - (u.1 : ℤ), (pr.1.2 : ℤ) - (u.2 : ℤ))) := by
          intro pr hpr; rcases Finset.mem_filter.mp hpr with ⟨hP, h1, h2, h3, hC, hR⟩
          refine Finset.mem_filter.mpr ⟨hP, h1.symm, h2.symm, h3, hC, ?_⟩
          have hHEq := bdyLineHeight_eq_of_collinear_ne h1.symm h2.symm hC
          change RB2 < bdyLineHeight (u, pr.1); rw [hHEq]; exact hR
        exact_mod_cast le_trans (Finset.card_le_card hImg) (Finset.card_le_card hSub2)
      exact le_trans hEqCard hB
    have hDec : (W.card : ℝ) = ∑ g ∈ W_pre, ((W.filter fun f => proj f = g).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := proj) (s := W) (t := W_pre) hMaps)
    rw [hDec, pow_succ]
    calc _ ≤ ∑ _g ∈ W_pre, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := Finset.sum_le_sum hFib
      _ = (W_pre.card : ℝ) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ k * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right ih (by have : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)); positivity)

/-- Helper: counting unconstrained `k`-triple Band-3 walks ENDING at fixed point `b` (`≤ (24 n² ln n)^k`). -/
private lemma card_band3_walk_to_le {n RB2 k : ℕ} (hn3 : 3 ≤ n) (hRB2 : 1 ≤ RB2)
    (b : Fin n × Fin n) :
    (((Finset.univ : Finset (Fin (2 * k + 1) → Fin n × Fin n)).filter fun f =>
        f ⟨2 * k, by omega⟩ = b ∧
        ∀ t : Fin k,
          f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 1, by omega⟩ ∧
          f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
          f ⟨2 * t.1 + 1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
          Collinear (toZ (f ⟨2 * t.1, by omega⟩)) (toZ (f ⟨2 * t.1 + 1, by omega⟩))
            (toZ (f ⟨2 * t.1 + 2, by omega⟩)) ∧
          RB2 < bdyLineHeight (f ⟨2 * t.1, by omega⟩, f ⟨2 * t.1 + 2, by omega⟩)).card : ℝ) ≤
      (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ k := by
  let rev : (Fin (2 * k + 1) → Fin n × Fin n) → (Fin (2 * k + 1) → Fin n × Fin n) :=
    fun f i => f ⟨2 * k - i.1, by omega⟩
  have hInj : Function.Injective rev := fun f₁ f₂ h => by
    funext i; have := congrFun h ⟨2 * k - i.1, by omega⟩
    simpa [rev, show 2 * k - (2 * k - i.1) = i.1 by omega] using this
  have hImg : ((Finset.univ : Finset (Fin (2 * k + 1) → Fin n × Fin n)).filter fun f =>
        f ⟨2 * k, by omega⟩ = b ∧
        ∀ t : Fin k,
          f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 1, by omega⟩ ∧
          f ⟨2 * t.1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
          f ⟨2 * t.1 + 1, by omega⟩ ≠ f ⟨2 * t.1 + 2, by omega⟩ ∧
          Collinear (toZ (f ⟨2 * t.1, by omega⟩)) (toZ (f ⟨2 * t.1 + 1, by omega⟩))
            (toZ (f ⟨2 * t.1 + 2, by omega⟩)) ∧
          RB2 < bdyLineHeight (f ⟨2 * t.1, by omega⟩, f ⟨2 * t.1 + 2, by omega⟩)).image rev ⊆
      (Finset.univ : Finset (Fin (2 * k + 1) → Fin n × Fin n)).filter fun g =>
        g ⟨0, by omega⟩ = b ∧
        ∀ t : Fin k,
          g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 1, by omega⟩ ∧
          g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          g ⟨2 * t.1 + 1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          Collinear (toZ (g ⟨2 * t.1, by omega⟩)) (toZ (g ⟨2 * t.1 + 1, by omega⟩))
            (toZ (g ⟨2 * t.1 + 2, by omega⟩)) ∧
          RB2 < bdyLineHeight (g ⟨2 * t.1, by omega⟩, g ⟨2 * t.1 + 2, by omega⟩) := by
    intro g hg; rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
    rcases (Finset.mem_filter.mp hf).2 with ⟨hb, hT⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [rev] using hb, fun t => ?_⟩
    have hTs := hT ⟨k - 1 - t.1, by omega⟩
    have hE0 : (⟨2 * k - 2 * t.1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * (k - 1 - t.1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hE1 : (⟨2 * k - (2 * t.1 + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * (k - 1 - t.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hE2 : (⟨2 * k - (2 * t.1 + 2), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * (k - 1 - t.1), by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp [rev]; rw [hE0, hE1, hE2]
    exact ⟨hTs.2.2.1.symm, hTs.2.1.symm, hTs.1.symm, (collinear_symm_123 hTs.2.2.2.1).2.2.1,
      by rw [bdyLineHeight_symm]; exact hTs.2.2.2.2⟩
  rw [← Finset.card_image_of_injective _ hInj]
  exact le_trans (by exact_mod_cast Finset.card_le_card hImg) (card_band3_walk_from_le hn3 hRB2 b)

/-- Exact membership equivalence between discrete `paperRefinedCellPts` and `paperRefinedStripPoly.toSet`. -/
private lemma mem_paperRefinedCellPts_iff_stripPoly {n R0 M_dir : ℕ} (hn : 0 < n) (hM : 0 < M_dir)
    (c : PaperRefinedCell R0) (u : Fin n × Fin n) :
    u ∈ paperRefinedCellPts hn R0 M_dir c ↔
      ((u.1.1 : ℝ) / (n : ℝ), (u.2.1 : ℝ) / (n : ℝ)) ∈ (paperRefinedStripPoly R0 M_dir hM c).toSet := by
  rw [paperRefinedStripPoly_toSet_eq]
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold paperRefinedCellPts paperRefinedPoly
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
    paperRefinedCellOfReal_eq_ofPt hn R0 M_dir u]
  constructor
  · intro h; exact ⟨by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr u.1.2),
      by positivity, (div_lt_one hnPos).mpr (Nat.cast_lt.mpr u.2.2), h⟩
  · intro h; exact h.2.2.2.2

set_option maxHeartbeats 10500000 in
/-- **PURE-GEOMETRIC `P₁₈` ARITHMETIC SMOOTHNESS FOR MACRO TIER-0 `conResGeo` (`conResGeo_tier0_smooth_of_arithP18`)**:
    For `RB2 = ⌊n^{η₁}⌋`, any length `L ≥ 19` (applied at `L = p.Mstk - 1`), any pure-macro Tier-0
    template `T_suf`, uniform `O(1)` `StripPoly` path constant `C_sp` across `r ∈ [8, 18]`, and
    `P₁₈` smoothness tolerance `ε_arith` at `(z, z')` (`x ≠ z`, `x ≠ z'`):
    1. Uniform upper bound `|conResGeo (tier0 x z T_suf)| ≤ C_sp * 24^(L - 18) * (n² (1 + ln n))^L / n²`;
    2. Exact arithmetic smoothness with `D₀`-independent `ε_arith` coefficient `24^(L - 18)`:
       ```
       |card(conResGeo (tier0 x z T_suf)) - card(conResGeo (tier0 x z' T_suf))|
         ≤ (24^(L - 18) * ε_arith + C_glue / RB2) * (n² (1 + ln n))^L / n²!
       ```
    Handles ALL cross-gluing collisions (vertex, Band-1 pair, Band-3 line, endpoint `y ∈ {z, z'}`)
    with `1 / RB2` savings via `stripPolyPathCount_O1_upper_bound` (`8 ≤ r ≤ 18`), `card_band3_walk_from_le`,
    and `card_bdyLineHeight_le_R0_le`! -/
theorem conResGeo_tier0_smooth_of_arithP18
    {n M_dir RB2 R_bdy m_micro D₀ L : ℕ}
    (hn3 : 3 ≤ n) (hM : 0 < M_dir)
    (hRB2 : 1 ≤ RB2) (hRB2LeN : RB2 ≤ n)
    (hRB2Eq : RB2 = Nat.floor ((n : ℝ) ^ certScheduleBaseActual.eta1))
    (hm : 0 < m_micro) (hL19 : 19 ≤ L)
    (T_suf : Band3PathTemplateRes certScheduleBaseActual.R0 M_dir m_micro D₀ L)
    (hMacSuf : ∀ i : Fin (2 * L + 1), 1 ≤ i.1 → i.1 < 2 * L →
      (T_suf.region i).1.isLeft ∧ (T_suf.region i).2 = none)
    {C_sp ε_arith : ℝ} (hCsp0 : 0 ≤ C_sp) (hε0 : 0 ≤ ε_arith)
    (hSpUp : ∀ (r : ℕ), 8 ≤ r → r ≤ 18 →
      ∀ (P_v : Fin (r - 1) → StripPoly) (P_m : Fin r → StripPoly) (a b : Fin n × Fin n),
        stripPolyPathCount certScheduleBaseActual.R0 ((n : ℝ) ^ certScheduleBaseActual.eta1) P_v P_m a b ≤
          C_sp * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ r / ((n : ℝ) ^ 2))
    (x z z' : Fin n × Fin n) (hxz : x ≠ z) (hxz' : x ≠ z')
    (hP18 :
      let p := certScheduleBaseActual
      let L₁ := L - 18
      let P_v18 : Fin 17 → StripPoly := fun j =>
        paperRefinedStripPoly p.R0 M_dir hM (band3RegionResCell (T_suf.region ⟨2 * L₁ + 2 * (j.1 + 1), by omega⟩))
      let P_m18 : Fin 18 → StripPoly := fun j =>
        paperRefinedStripPoly p.R0 M_dir hM (band3RegionResCell (T_suf.region ⟨2 * L₁ + 2 * j.1 + 1, by omega⟩))
      ∀ y : Fin n × Fin n, y ≠ z → y ≠ z' →
        |stripPolyPathCount p.R0 ((n : ℝ) ^ p.eta1) P_v18 P_m18 y z -
          stripPolyPathCount p.R0 ((n : ℝ) ^ p.eta1) P_v18 P_m18 y z'| ≤
        ε_arith * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2)) :
    let p := certScheduleBaseActual
    let hn : 0 < n := by omega
    let D := Fintype.card (PaperBand1DirIdx p.R0)
    let C_glue : ℝ :=
      2 * ((2 * L : ℝ) * 3 * ((D : ℝ) + 1) * C_sp * (24 : ℝ) ^ (L - 19) +
        (2 * L : ℝ) * 35 * (3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp) * (24 : ℝ) ^ (L - 18) +
        (L : ℝ) * 18 * (9 * (24 : ℝ) ^ 17 * C_sp) * (24 : ℝ) ^ (L - 18)) +
      6 * C_sp * (24 : ℝ) ^ (L - 19)
    ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z T_suf)).card : ℝ) ≤
      C_sp * (24 : ℝ) ^ (L - 18) * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ L / ((n : ℝ) ^ 2) ∧
    |((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z T_suf)).card : ℝ) -
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z' T_suf)).card : ℝ)| ≤
      ((24 : ℝ) ^ (L - 18) * ε_arith + C_glue / (RB2 : ℝ)) *
        ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ L / ((n : ℝ) ^ 2) := by
  intro p hn D C_glue
  set L₁ := L - 18
  have hL1Pos : 1 ≤ L₁ := by omega
  have hLSum : L₁ + 18 = L := by omega
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRB2Pos : (0 : ℝ) < (RB2 : ℝ) := Nat.cast_pos.mpr hRB2
  have hRB2Ge1 : (1 : ℝ) ≤ (RB2 : ℝ) := by exact_mod_cast hRB2
  have hLogGe1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ)))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hLogLe1 : Real.log (n : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
  set B : ℝ := (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))
  have hBPos : 0 < B := by dsimp [B]; positivity
  have hLogB : (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ B := by dsimp [B]; nlinarith [sq_nonneg (n : ℝ)]
  have hRB2Iff : ∀ k : ℕ, RB2 < k ↔ (n : ℝ) ^ p.eta1 < (k : ℝ) := fun k => by
    rw [hRB2Eq]; exact Nat.floor_lt (Real.rpow_nonneg hnPos.le _)
  have hMacReg : ∀ (i : Fin (2 * L + 1)) (hi1 : 1 ≤ i.1) (hi2 : i.1 < 2 * L),
      band3RegionResPts hn p.R0 M_dir hm D₀ (T_suf.region i) =
        paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (T_suf.region i)) := fun i hi1 hi2 => by
    have hM' := hMacSuf i hi1 hi2
    rcases hReg : T_suf.region i with ⟨reg, opt⟩
    rw [hReg] at hM'
    rcases hM' with ⟨hLft, rfl⟩
    cases reg with
    | inl c => rfl
    | inr _ => simp at hLft
  let P_v18 : Fin 17 → StripPoly := fun j =>
    paperRefinedStripPoly p.R0 M_dir hM (band3RegionResCell (T_suf.region ⟨2 * L₁ + 2 * (j.1 + 1), by omega⟩))
  let P_m18 : Fin 18 → StripPoly := fun j =>
    paperRefinedStripPoly p.R0 M_dir hM (band3RegionResCell (T_suf.region ⟨2 * L₁ + 2 * j.1 + 1, by omega⟩))
  -- Prefix family `G₁` of length `L₁` starting at `x`, and 18-triple `StripPoly` family `G₂(y, w)`:
  let G₁ : Finset (Fin (2 * L₁ + 1) → Fin n × Fin n) := Finset.univ.filter fun f₁ =>
    Function.Injective f₁ ∧ f₁ ⟨0, by omega⟩ = x ∧
    (∀ i : Fin (2 * L₁ + 1), 1 ≤ i.1 → f₁ i ∈ paperRefinedCellPts hn p.R0 M_dir (band3RegionResCell (T_suf.region ⟨i.1, by omega⟩))) ∧
    (∀ i j : Fin (2 * L₁ + 1), i ≠ j → p.R0 < bdyLineHeight (f₁ i, f₁ j)) ∧
    (∀ t : Fin L₁, Collinear (toZ (f₁ ⟨2 * t.1, by omega⟩)) (toZ (f₁ ⟨2 * t.1 + 1, by omega⟩)) (toZ (f₁ ⟨2 * t.1 + 2, by omega⟩)) ∧
      RB2 < bdyLineHeight (f₁ ⟨2 * t.1, by omega⟩, f₁ ⟨2 * t.1 + 2, by omega⟩)) ∧
    (∀ t₁ t₂ : Fin L₁, t₁ ≠ t₂ →
      ¬ Collinear (toZ (f₁ ⟨2 * t₁.1, by omega⟩)) (toZ (f₁ ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (f₁ ⟨2 * t₂.1, by omega⟩)) ∨
      ¬ Collinear (toZ (f₁ ⟨2 * t₁.1, by omega⟩)) (toZ (f₁ ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (f₁ ⟨2 * t₂.1 + 2, by omega⟩)))
  let G₂ : (Fin n × Fin n) → (Fin n × Fin n) → Finset (Fin 37 → Fin n × Fin n) := fun y w =>
    Finset.univ.filter (IsStripPolyGeoPath p.R0 ((n : ℝ) ^ p.eta1) P_v18 P_m18 y w)
  have hG1Card : (G₁.card : ℝ) ≤ (24 : ℝ) ^ L₁ * B ^ L₁ := by
    have hSub : G₁ ⊆ (Finset.univ.filter fun f₁ : Fin (2 * L₁ + 1) → Fin n × Fin n =>
        f₁ ⟨0, by omega⟩ = x ∧ ∀ t : Fin L₁,
          f₁ ⟨2 * t.1, by omega⟩ ≠ f₁ ⟨2 * t.1 + 1, by omega⟩ ∧
          f₁ ⟨2 * t.1, by omega⟩ ≠ f₁ ⟨2 * t.1 + 2, by omega⟩ ∧
          f₁ ⟨2 * t.1 + 1, by omega⟩ ≠ f₁ ⟨2 * t.1 + 2, by omega⟩ ∧
          Collinear (toZ (f₁ ⟨2 * t.1, by omega⟩)) (toZ (f₁ ⟨2 * t.1 + 1, by omega⟩)) (toZ (f₁ ⟨2 * t.1 + 2, by omega⟩)) ∧
          RB2 < bdyLineHeight (f₁ ⟨2 * t.1, by omega⟩, f₁ ⟨2 * t.1 + 2, by omega⟩)) := by
      intro f₁ hf₁; rcases (Finset.mem_filter.mp hf₁).2 with ⟨hInj, h0, _, _, hT, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun t =>
        ⟨fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
         fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
         fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega, (hT t).1, (hT t).2⟩⟩
    calc (G₁.card : ℝ) ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ L₁ :=
          le_trans (Nat.cast_le.mpr (Finset.card_le_card hSub)) (card_band3_walk_from_le hn3 hRB2 x)
      _ = (24 : ℝ) ^ L₁ * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ L₁ := by rw [← mul_pow]; congr 1; ring
      _ ≤ (24 : ℝ) ^ L₁ * B ^ L₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLogB _) (by positivity)
  have hLineCard : ∀ {a b : Fin n × Fin n}, a ≠ b → RB2 < bdyLineHeight (a, b) →
      ((primLinePts a b).card : ℝ) ≤ 3 * (n : ℝ) / (RB2 : ℝ) := fun hab hGt => by
    have h1 := card_primLinePts_le_of_rInf_gt hRB2 hab hGt
    have h1Le : (1 : ℝ) ≤ (n : ℝ) / (RB2 : ℝ) := (one_le_div hRB2Pos).mpr (by exact_mod_cast hRB2LeN)
    have hEq : 2 * (n : ℝ) / (RB2 : ℝ) + (n : ℝ) / (RB2 : ℝ) = 3 * (n : ℝ) / (RB2 : ℝ) := by ring
    linarith
  -- Helper: count `f₁ ∈ G₁` hitting a single `bdyLineHeight (f₁ i₁, w) ≤ R0` at slot `1 ≤ i₁ ≤ 2 * L₁` (`≤ 3(D+1)/RB2 * 24^(L₁-1) * B^L₁`)!
  have hG1HitBd : ∀ (w : Fin n × Fin n) (i₁ : Fin (2 * L₁ + 1)), 1 ≤ i₁.1 →
      ((G₁.filter fun f₁ => bdyLineHeight (f₁ i₁, w) ≤ p.R0).card : ℝ) ≤
        3 * ((D : ℝ) + 1) * (1 / (RB2 : ℝ)) * (24 : ℝ) ^ (L₁ - 1) * B ^ L₁ := fun w i₁ hi1 => by
    set t₁ : ℕ := (i₁.1 - 1) / 2
    have ht1Lt : t₁ < L₁ := by omega
    have hiCase : i₁.1 = 2 * t₁ + 1 ∨ i₁.1 = 2 * t₁ + 2 := by omega
    set F := G₁.filter fun f₁ => bdyLineHeight (f₁ i₁, w) ≤ p.R0
    -- Project `f₁` to `(pre, u, v_other, suf)` where `pre` has length `t₁`, `u = f₁ i₁`, `v_other` is the other point of triple `t₁`, `suf` has length `L₁ - 1 - t₁`:
    let W_pre := (Finset.univ : Finset (Fin (2 * t₁ + 1) → Fin n × Fin n)).filter fun g =>
      g ⟨0, by omega⟩ = x ∧ ∀ t : Fin t₁,
        g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 1, by omega⟩ ∧ g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
        g ⟨2 * t.1 + 1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
        Collinear (toZ (g ⟨2 * t.1, by omega⟩)) (toZ (g ⟨2 * t.1 + 1, by omega⟩)) (toZ (g ⟨2 * t.1 + 2, by omega⟩)) ∧
        RB2 < bdyLineHeight (g ⟨2 * t.1, by omega⟩, g ⟨2 * t.1 + 2, by omega⟩)
    let U_w := (Finset.univ : Finset (Fin n × Fin n)).filter fun u => bdyLineHeight (u, w) ≤ p.R0
    let proj1 : (Fin (2 * L₁ + 1) → Fin n × Fin n) → (Fin (2 * t₁ + 1) → Fin n × Fin n) × (Fin n × Fin n) :=
      fun f₁ => (fun k => f₁ ⟨k.1, by omega⟩, f₁ i₁)
    have hMaps1 : ∀ f₁ ∈ F, proj1 f₁ ∈ W_pre ×ˢ U_w := fun f₁ hf₁ => by
      rcases Finset.mem_filter.mp hf₁ with ⟨hfG, hHit⟩
      rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, h0, _, _, hT, _⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun t =>
        ⟨fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
         fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
         fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
         (hT ⟨t.1, by omega⟩).1, (hT ⟨t.1, by omega⟩).2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHit⟩⟩
    have hFib1 : ∀ gu ∈ W_pre ×ˢ U_w, ((F.filter fun f₁ => proj1 f₁ = gu).card : ℝ) ≤
        (3 * (n : ℝ) / (RB2 : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (L₁ - 1 - t₁) := fun ⟨g, u⟩ _ => by
      set a := g ⟨2 * t₁, by omega⟩
      by_cases hau : a = u
      · have hEmp : F.filter (fun f₁ => proj1 f₁ = (g, u)) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f₁ hf₁ => by
          rcases Finset.mem_filter.mp hf₁ with ⟨hfF, hfP⟩
          have hInj := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2.1
          have hA : f₁ ⟨2 * t₁, by omega⟩ = a := congrFun (congrArg Prod.fst hfP) ⟨2 * t₁, by omega⟩
          have hU : f₁ i₁ = u := congrArg Prod.snd hfP
          have := congrArg Fin.val (hInj (hA.trans (hau.trans hU.symm))); dsimp at this; omega
        rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
      · by_cases hHt : RB2 < bdyLineHeight (a, u)
        · let oSlot : Fin (2 * L₁ + 1) := if i₁.1 = 2 * t₁ + 1 then ⟨2 * t₁ + 2, by omega⟩ else ⟨2 * t₁ + 1, by omega⟩
          have hMaps2 : ∀ f₁ ∈ F.filter (fun f₁ => proj1 f₁ = (g, u)), f₁ oSlot ∈ primLinePts a u := fun f₁ hf₁ => by
            rcases Finset.mem_filter.mp hf₁ with ⟨hfF, hfP⟩
            have hA : f₁ ⟨2 * t₁, by omega⟩ = a := congrFun (congrArg Prod.fst hfP) ⟨2 * t₁, by omega⟩
            have hU : f₁ i₁ = u := congrArg Prod.snd hfP
            have hCol := ((Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2.2.2.2.2.1 ⟨t₁, ht1Lt⟩).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hiCase with h1 | h2
            · have hiEq : i₁ = ⟨2 * t₁ + 1, by omega⟩ := Fin.ext h1
              have hoEq : oSlot = ⟨2 * t₁ + 2, by omega⟩ := by dsimp [oSlot]; rw [if_pos h1]
              rw [hoEq]; rw [hiEq] at hU; rw [hA, hU] at hCol; exact hCol
            · have hiEq : i₁ = ⟨2 * t₁ + 2, by omega⟩ := Fin.ext h2
              have hoEq : oSlot = ⟨2 * t₁ + 1, by omega⟩ := by dsimp [oSlot]; rw [if_neg (by omega)]
              rw [hoEq]; rw [hiEq] at hU; rw [hA, hU] at hCol; exact (collinear_symm_123 hCol).2.1
          have hFib2 : ∀ v ∈ primLinePts a u,
              (((F.filter fun f₁ => proj1 f₁ = (g, u)).filter fun f₁ => f₁ oSlot = v).card : ℝ) ≤
                (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (L₁ - 1 - t₁) := fun v _ => by
            set b := if i₁.1 = 2 * t₁ + 1 then v else u
            let projS : (Fin (2 * L₁ + 1) → Fin n × Fin n) → (Fin (2 * (L₁ - 1 - t₁) + 1) → Fin n × Fin n) :=
              fun f₁ k => f₁ ⟨2 * (t₁ + 1) + k.1, by omega⟩
            have hInjS : Set.InjOn projS (((F.filter fun f₁ => proj1 f₁ = (g, u)).filter fun f₁ => f₁ oSlot = v) : Set _) := by
              intro f₁ hf₁ f₂ hf₂ hEq
              have hP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
              have hP2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
              have hO1 := (Finset.mem_filter.mp hf₁).2; have hO2 := (Finset.mem_filter.mp hf₂).2
              funext k
              by_cases hk : k.1 < 2 * t₁ + 1
              · exact (congrFun (congrArg Prod.fst hP1) ⟨k.1, hk⟩).trans (congrFun (congrArg Prod.fst hP2) ⟨k.1, hk⟩).symm
              · by_cases hk2 : k.1 < 2 * (t₁ + 1)
                · by_cases hkI : k = i₁
                  · rw [hkI]; exact (congrArg Prod.snd hP1).trans (congrArg Prod.snd hP2).symm
                  · have hkNeI : k.1 ≠ i₁.1 := fun h => hkI (Fin.ext h)
                    have hkO : k = oSlot := Fin.ext (by dsimp only [oSlot]; split_ifs <;> dsimp only <;> omega)
                    rw [hkO]; exact hO1.trans hO2.symm
                · have hS := congrFun hEq ⟨k.1 - 2 * (t₁ + 1), by omega⟩
                  simpa [projS, show 2 * (t₁ + 1) + (k.1 - 2 * (t₁ + 1)) = k.1 by omega] using hS
            have hImgS : (((F.filter fun f₁ => proj1 f₁ = (g, u)).filter fun f₁ => f₁ oSlot = v).image projS) ⊆
                (Finset.univ.filter fun h : Fin (2 * (L₁ - 1 - t₁) + 1) → Fin n × Fin n =>
                  h ⟨0, by omega⟩ = b ∧ ∀ t : Fin (L₁ - 1 - t₁),
                    h ⟨2 * t.1, by omega⟩ ≠ h ⟨2 * t.1 + 1, by omega⟩ ∧ h ⟨2 * t.1, by omega⟩ ≠ h ⟨2 * t.1 + 2, by omega⟩ ∧
                    h ⟨2 * t.1 + 1, by omega⟩ ≠ h ⟨2 * t.1 + 2, by omega⟩ ∧
                    Collinear (toZ (h ⟨2 * t.1, by omega⟩)) (toZ (h ⟨2 * t.1 + 1, by omega⟩)) (toZ (h ⟨2 * t.1 + 2, by omega⟩)) ∧
                    RB2 < bdyLineHeight (h ⟨2 * t.1, by omega⟩, h ⟨2 * t.1 + 2, by omega⟩)) := by
              intro h hh; rcases Finset.mem_image.mp hh with ⟨f₁, hf₁, rfl⟩
              rcases Finset.mem_filter.mp hf₁ with ⟨hfP1, hfO⟩
              rcases Finset.mem_filter.mp hfP1 with ⟨hfF, hfP⟩
              rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2 with ⟨hInj, _, _, _, hT, _⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun t => ?_⟩
              · dsimp only [projS, b]; split_ifs with h1
                · have hSlot : (⟨2 * (t₁ + 1) + 0, by omega⟩ : Fin (2 * L₁ + 1)) = oSlot :=
                    Fin.ext (by dsimp only [oSlot]; rw [if_pos h1]; dsimp only; omega)
                  rw [hSlot]; exact hfO
                · have hSlot : (⟨2 * (t₁ + 1) + 0, by omega⟩ : Fin (2 * L₁ + 1)) = i₁ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hSlot]; exact congrArg Prod.snd hfP
              · have hTs := hT ⟨t₁ + 1 + t.1, by omega⟩
                have hE0 : (⟨2 * (t₁ + 1) + 2 * t.1, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * (t₁ + 1 + t.1), by omega⟩ := Fin.ext (by dsimp; omega)
                have hE1 : (⟨2 * (t₁ + 1) + (2 * t.1 + 1), by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * (t₁ + 1 + t.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hE2 : (⟨2 * (t₁ + 1) + (2 * t.1 + 2), by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * (t₁ + 1 + t.1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                dsimp [projS]; rw [hE0, hE1, hE2]
                exact ⟨fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
                  fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
                  fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega, hTs.1, hTs.2⟩
            rw [← Finset.card_image_of_injOn hInjS]
            exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgS)) (card_band3_walk_from_le hn3 hRB2 b)
          have hDec2 : ((F.filter fun f₁ => proj1 f₁ = (g, u)).card : ℝ) =
              ∑ v ∈ primLinePts a u, (((F.filter fun f₁ => proj1 f₁ = (g, u)).filter fun f₁ => f₁ oSlot = v).card : ℝ) := by
            exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun f₁ : Fin (2 * L₁ + 1) → Fin n × Fin n => f₁ oSlot) hMaps2)
          rw [hDec2]
          calc _ ≤ ∑ _v ∈ primLinePts a u, (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (L₁ - 1 - t₁) := Finset.sum_le_sum hFib2
            _ = ((primLinePts a u).card : ℝ) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (L₁ - 1 - t₁) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (3 * (n : ℝ) / (RB2 : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (L₁ - 1 - t₁) :=
                mul_le_mul_of_nonneg_right (hLineCard hau hHt) (by positivity)
        · have hEmp : F.filter (fun f₁ => proj1 f₁ = (g, u)) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f₁ hf₁ => by
            rcases Finset.mem_filter.mp hf₁ with ⟨hfF, hfP⟩
            have hG := (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2
            have hA : f₁ ⟨2 * t₁, by omega⟩ = a := congrFun (congrArg Prod.fst hfP) ⟨2 * t₁, by omega⟩
            have hU : f₁ i₁ = u := congrArg Prod.snd hfP
            have hT := hG.2.2.2.2.1 ⟨t₁, ht1Lt⟩
            apply hHt
            rcases hiCase with h1 | h2
            · have hiEq : i₁ = ⟨2 * t₁ + 1, by omega⟩ := Fin.ext h1
              rw [hiEq] at hU
              have hNe2 : a ≠ f₁ ⟨2 * t₁ + 2, by omega⟩ := fun h => by
                have := congrArg Fin.val (hG.1 (hA.trans h)); dsimp at this; omega
              rw [bdyLineHeight_eq_of_collinear_ne hau hNe2 (by have hC := hT.1; rw [hA, hU] at hC; exact hC), ← hA]; exact hT.2
            · have hiEq : i₁ = ⟨2 * t₁ + 2, by omega⟩ := Fin.ext h2
              rw [hiEq] at hU; rw [← hA, ← hU]; exact hT.2
          rw [hEmp, Finset.card_empty, Nat.cast_zero]; positivity
    have hDec1 : (F.card : ℝ) = ∑ gu ∈ W_pre ×ˢ U_w, ((F.filter fun f₁ => proj1 f₁ = gu).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := proj1) hMaps1)
    rw [hDec1]
    have hWpreB := card_band3_walk_from_le (k := t₁) hn3 hRB2 x
    have hUwB := card_bdyLineHeight_le_R0_le (by omega) p.R0_pos w
    calc _ ≤ ((W_pre ×ˢ U_w).card : ℝ) * ((3 * (n : ℝ) / (RB2 : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (L₁ - 1 - t₁)) := by
            calc _ ≤ ∑ _gu ∈ W_pre ×ˢ U_w, _ := Finset.sum_le_sum hFib1
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (W_pre.card : ℝ) * (U_w.card : ℝ) * ((3 * (n : ℝ) / (RB2 : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (L₁ - 1 - t₁)) := by
            rw [Finset.card_product, Nat.cast_mul]
      _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ t₁ * (((D : ℝ) + 1) * (n : ℝ)) *
            ((3 * (n : ℝ) / (RB2 : ℝ)) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (L₁ - 1 - t₁)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hWpreB hUwB (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 3 * ((D : ℝ) + 1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (t₁ + (L₁ - 1 - t₁)) := by
            rw [pow_add]; ring
      _ = 3 * ((D : ℝ) + 1) * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) * ((24 : ℝ) ^ (L₁ - 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (L₁ - 1)) := by
            rw [show t₁ + (L₁ - 1 - t₁) = L₁ - 1 by omega, ← mul_pow]; congr 2; ring
      _ ≤ 3 * ((D : ℝ) + 1) * (1 / (RB2 : ℝ)) * B * ((24 : ℝ) ^ (L₁ - 1) * B ^ (L₁ - 1)) := by
            have hN2LeB : (n : ℝ) ^ 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg (n : ℝ)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hN2LeB (by positivity))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLogB _) (by positivity)) (by positivity) (by positivity)
      _ = 3 * ((D : ℝ) + 1) * (1 / (RB2 : ℝ)) * (24 : ℝ) ^ (L₁ - 1) * B ^ L₁ := by
            rw [show B ^ L₁ = B * B ^ (L₁ - 1) by conv_lhs => rw [show L₁ = (L₁ - 1) + 1 by omega, pow_succ]; ring]; ring
  -- Helper: count `f₁ ∈ G₁` hitting a single exact endpoint `f₁ (2 * L₁) = w` (`≤ 3 / RB2 * 24^(L₁-1) * B^L₁`)!
  have hG1EndEq : ∀ w : Fin n × Fin n,
      ((G₁.filter fun f₁ => f₁ ⟨2 * L₁, by omega⟩ = w).card : ℝ) ≤
        3 * (1 / (RB2 : ℝ)) * (24 : ℝ) ^ (L₁ - 1) * B ^ L₁ := fun w => by
    let F := G₁.filter fun f₁ => f₁ ⟨2 * L₁, by omega⟩ = w
    let W_pre := (Finset.univ : Finset (Fin (2 * (L₁ - 1) + 1) → Fin n × Fin n)).filter fun g =>
      g ⟨0, by omega⟩ = x ∧ ∀ t : Fin (L₁ - 1),
        g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 1, by omega⟩ ∧ g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
        g ⟨2 * t.1 + 1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
        Collinear (toZ (g ⟨2 * t.1, by omega⟩)) (toZ (g ⟨2 * t.1 + 1, by omega⟩)) (toZ (g ⟨2 * t.1 + 2, by omega⟩)) ∧
        RB2 < bdyLineHeight (g ⟨2 * t.1, by omega⟩, g ⟨2 * t.1 + 2, by omega⟩)
    let proj : (Fin (2 * L₁ + 1) → Fin n × Fin n) → (Fin (2 * (L₁ - 1) + 1) → Fin n × Fin n) :=
      fun f₁ k => f₁ ⟨k.1, by omega⟩
    have hMaps : ∀ f₁ ∈ F, proj f₁ ∈ W_pre := fun f₁ hf₁ => by
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2 with ⟨hInj, h0, _, _, hT, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun t =>
        ⟨fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
         fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
         fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
         (hT ⟨t.1, by omega⟩).1, (hT ⟨t.1, by omega⟩).2⟩⟩
    have hFib : ∀ g ∈ W_pre, ((F.filter fun f₁ => proj f₁ = g).card : ℝ) ≤ 3 * (n : ℝ) / (RB2 : ℝ) := fun g _ => by
      set a := g ⟨2 * (L₁ - 1), by omega⟩
      by_cases hE : (F.filter fun f₁ => proj f₁ = g) = ∅
      · rw [hE, Finset.card_empty, Nat.cast_zero]; positivity
      · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
        have hf0G := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).1).2
        have hf0A : f₀ ⟨2 * (L₁ - 1), by omega⟩ = a := congrFun (Finset.mem_filter.mp hf₀).2 ⟨2 * (L₁ - 1), by omega⟩
        have hf0W : f₀ ⟨2 * L₁, by omega⟩ = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).2
        have haw : a ≠ w := fun h => by
          have := congrArg Fin.val (hf0G.1 (hf0A.trans (h.trans hf0W.symm))); dsimp at this; omega
        have hHt : RB2 < bdyLineHeight (a, w) := by
          have hT := (hf0G.2.2.2.2.1 ⟨L₁ - 1, by omega⟩).2
          have hEqE : (⟨2 * (L₁ - 1) + 2, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * L₁, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hEqE, hf0A, hf0W] at hT; exact hT
        have hInjM : Set.InjOn (fun f₁ : Fin (2 * L₁ + 1) → Fin n × Fin n => f₁ ⟨2 * L₁ - 1, by omega⟩)
            (F.filter fun f₁ => proj f₁ = g : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
          have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
          have hW1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
          have hW2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
          funext k
          by_cases hk : k.1 < 2 * (L₁ - 1) + 1
          · exact (congrFun hP1 ⟨k.1, hk⟩).trans (congrFun hP2 ⟨k.1, hk⟩).symm
          · rcases (by have := k.2; omega : k.1 = 2 * L₁ - 1 ∨ k.1 = 2 * L₁) with h1 | h2
            · rw [show k = ⟨2 * L₁ - 1, by omega⟩ from Fin.ext h1]; exact hEq
            · rw [show k = ⟨2 * L₁, by omega⟩ from Fin.ext h2]; exact hW1.trans hW2.symm
        have hImgM : (F.filter fun f₁ => proj f₁ = g).image (fun f₁ => f₁ ⟨2 * L₁ - 1, by omega⟩) ⊆ primLinePts a w := by
          intro m hm; rcases Finset.mem_image.mp hm with ⟨f₁, hf₁, rfl⟩
          have hA : f₁ ⟨2 * (L₁ - 1), by omega⟩ = a := congrFun (Finset.mem_filter.mp hf₁).2 ⟨2 * (L₁ - 1), by omega⟩
          have hW : f₁ ⟨2 * L₁, by omega⟩ = w := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
          have hCol := ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1).2.2.2.2.2.1 ⟨L₁ - 1, by omega⟩).1
          have hEq1 : (⟨2 * (L₁ - 1) + 1, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * L₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hEq2 : (⟨2 * (L₁ - 1) + 2, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * L₁, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hEq1, hEq2, hA, hW] at hCol
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (collinear_symm_123 hCol).2.1⟩
        rw [← Finset.card_image_of_injOn hInjM]
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgM)) (hLineCard haw hHt)
    have hDec : (F.card : ℝ) = ∑ g ∈ W_pre, ((F.filter fun f₁ => proj f₁ = g).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := proj) hMaps)
    rw [hDec]
    have hNLeB : (n : ℝ) ≤ B := by
      have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      dsimp [B]; nlinarith
    calc _ ≤ (W_pre.card : ℝ) * (3 * (n : ℝ) / (RB2 : ℝ)) := by
            calc _ ≤ ∑ _g ∈ W_pre, (3 * (n : ℝ) / (RB2 : ℝ)) := Finset.sum_le_sum hFib
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ (L₁ - 1) * (3 * (n : ℝ) / (RB2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (card_band3_walk_from_le hn3 hRB2 x) (by positivity)
      _ = 3 * (1 / (RB2 : ℝ)) * (n : ℝ) * ((24 : ℝ) ^ (L₁ - 1) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ (L₁ - 1)) := by
            rw [← mul_pow]; ring
      _ ≤ 3 * (1 / (RB2 : ℝ)) * B * ((24 : ℝ) ^ (L₁ - 1) * B ^ (L₁ - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNLeB (by positivity))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLogB _) (by positivity)) (by positivity) (by positivity)
      _ = 3 * (1 / (RB2 : ℝ)) * (24 : ℝ) ^ (L₁ - 1) * B ^ L₁ := by
            rw [show B ^ L₁ = B * B ^ (L₁ - 1) by conv_lhs => rw [show L₁ = (L₁ - 1) + 1 by omega, pow_succ]; ring]; ring
  -- Helper: for FIXED `y, w, u₀` and interior slot `1 ≤ i₂ ≤ 35`, bound `#{f₂ ∈ G₂(y, w) | bdyLineHeight(u₀, f₂ i₂) ≤ R0}`!
  have hG2HitBd : ∀ (y w u₀ : Fin n × Fin n) (i₂ : Fin 37), 1 ≤ i₂.1 → i₂.1 ≤ 35 →
      (((G₂ y w).filter fun f₂ => bdyLineHeight (u₀, f₂ i₂) ≤ p.R0).card : ℝ) ≤
        3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)) := fun y w u₀ i₂ hi1 hi35 => by
    set t₂ : ℕ := (i₂.1 - 1) / 2
    have ht2Lt : t₂ < 18 := by omega
    have hiCase2 : i₂.1 = 2 * t₂ + 1 ∨ i₂.1 = 2 * t₂ + 2 := by dsimp only [t₂]; omega
    set F := (G₂ y w).filter fun f₂ => bdyLineHeight (u₀, f₂ i₂) ≤ p.R0
    let U_u0 := (Finset.univ : Finset (Fin n × Fin n)).filter fun u => bdyLineHeight (u, u₀) ≤ p.R0
    have hUu0B := card_bdyLineHeight_le_R0_le (by omega) p.R0_pos u₀
    by_cases htLe8 : t₂ ≤ 8
    · -- Forward `t₂` triples from `y`, hit `u = f₂ i₂ ∈ U_u0`, pick other point of triple `t₂` on `primLinePts`, finish by `17 - t₂ ≥ 9 ≥ 8` `StripPoly` path!
      set rSuf : ℕ := 17 - t₂
      have hrSuf8 : 8 ≤ rSuf := by omega
      have hrSuf18 : rSuf ≤ 18 := by omega
      let P_vS : Fin (rSuf - 1) → StripPoly := fun j => P_v18 ⟨t₂ + 1 + j.1, by omega⟩
      let P_mS : Fin rSuf → StripPoly := fun j => P_m18 ⟨t₂ + 1 + j.1, by omega⟩
      let W_pre := (Finset.univ : Finset (Fin (2 * t₂ + 1) → Fin n × Fin n)).filter fun g =>
        g ⟨0, by omega⟩ = y ∧ ∀ t : Fin t₂,
          g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 1, by omega⟩ ∧ g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          g ⟨2 * t.1 + 1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          Collinear (toZ (g ⟨2 * t.1, by omega⟩)) (toZ (g ⟨2 * t.1 + 1, by omega⟩)) (toZ (g ⟨2 * t.1 + 2, by omega⟩)) ∧
          RB2 < bdyLineHeight (g ⟨2 * t.1, by omega⟩, g ⟨2 * t.1 + 2, by omega⟩)
      let proj1 : (Fin 37 → Fin n × Fin n) → (Fin (2 * t₂ + 1) → Fin n × Fin n) × (Fin n × Fin n) :=
        fun f₂ => (fun k => f₂ ⟨k.1, by omega⟩, f₂ i₂)
      have hMaps1 : ∀ f₂ ∈ F, proj1 f₂ ∈ W_pre ×ˢ U_u0 := fun f₂ hf₂ => by
        rcases Finset.mem_filter.mp hf₂ with ⟨hfG, hHit⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, h0, _, _, _, _, hT, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun t =>
          ⟨fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
           fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
           fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
           (hT ⟨t.1, by omega⟩).1, (hRB2Iff _).mpr (hT ⟨t.1, by omega⟩).2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bdyLineHeight_symm]; exact hHit⟩⟩
      have hFib1 : ∀ gu ∈ W_pre ×ˢ U_u0, ((F.filter fun f₂ => proj1 f₂ = gu).card : ℝ) ≤
          (3 * (n : ℝ) / (RB2 : ℝ)) * (C_sp * B ^ rSuf / ((n : ℝ) ^ 2)) := fun ⟨g, u⟩ _ => by
        set a := g ⟨2 * t₂, by omega⟩
        by_cases hE : (F.filter fun f₂ => proj1 f₂ = (g, u)) = ∅
        · rw [hE, Finset.card_empty, Nat.cast_zero]; positivity
        · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
          have hf0G := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).1).2
          have hf0A : f₀ ⟨2 * t₂, by omega⟩ = a := congrFun (congrArg Prod.fst (Finset.mem_filter.mp hf₀).2) ⟨2 * t₂, by omega⟩
          have hf0U : f₀ i₂ = u := congrArg Prod.snd (Finset.mem_filter.mp hf₀).2
          have hau : a ≠ u := fun h => by
            have := congrArg Fin.val (hf0G.1 (hf0A.trans (h.trans hf0U.symm))); dsimp at this; omega
          have hHt : RB2 < bdyLineHeight (a, u) := by
            have hT := hf0G.2.2.2.2.2.2.1 ⟨t₂, ht2Lt⟩
            have hGt : RB2 < bdyLineHeight (f₀ ⟨2 * t₂, by omega⟩, f₀ ⟨2 * t₂ + 2, by omega⟩) := (hRB2Iff _).mpr hT.2
            rcases (by omega : i₂.1 = 2 * t₂ + 1 ∨ i₂.1 = 2 * t₂ + 2) with h1 | h2
            · have hiEq : i₂ = ⟨2 * t₂ + 1, by omega⟩ := Fin.ext h1
              rw [hiEq] at hf0U
              have hNe2 : a ≠ f₀ ⟨2 * t₂ + 2, by omega⟩ := fun h => by
                have := congrArg Fin.val (hf0G.1 (hf0A.trans h)); dsimp at this; omega
              rw [bdyLineHeight_eq_of_collinear_ne hau hNe2 (by have hC := hT.1; rw [hf0A, hf0U] at hC; exact hC), ← hf0A]; exact hGt
            · have hiEq : i₂ = ⟨2 * t₂ + 2, by omega⟩ := Fin.ext h2
              rw [hiEq] at hf0U; rw [← hf0A, ← hf0U]; exact hGt
          let oSlot : Fin 37 := if i₂.1 = 2 * t₂ + 1 then ⟨2 * t₂ + 2, by omega⟩ else ⟨2 * t₂ + 1, by omega⟩
          have hMaps2 : ∀ f₂ ∈ F.filter (fun f₂ => proj1 f₂ = (g, u)), f₂ oSlot ∈ primLinePts a u := fun f₂ hf₂ => by
            rcases Finset.mem_filter.mp hf₂ with ⟨hfF, hfP⟩
            have hA : f₂ ⟨2 * t₂, by omega⟩ = a := congrFun (congrArg Prod.fst hfP) ⟨2 * t₂, by omega⟩
            have hU : f₂ i₂ = u := congrArg Prod.snd hfP
            have hCol := ((Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2.2.2.2.2.2.2.1 ⟨t₂, ht2Lt⟩).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases (by omega : i₂.1 = 2 * t₂ + 1 ∨ i₂.1 = 2 * t₂ + 2) with h1 | h2
            · have hiEq : i₂ = ⟨2 * t₂ + 1, by omega⟩ := Fin.ext h1
              have hoEq : oSlot = ⟨2 * t₂ + 2, by omega⟩ := by dsimp [oSlot]; rw [if_pos h1]
              rw [hoEq]; rw [hiEq] at hU; rw [hA, hU] at hCol; exact hCol
            · have hiEq : i₂ = ⟨2 * t₂ + 2, by omega⟩ := Fin.ext h2
              have hoEq : oSlot = ⟨2 * t₂ + 1, by omega⟩ := by dsimp [oSlot]; rw [if_neg (by omega)]
              rw [hoEq]; rw [hiEq] at hU; rw [hA, hU] at hCol; exact (collinear_symm_123 hCol).2.1
          have hFib2 : ∀ v ∈ primLinePts a u,
              (((F.filter fun f₂ => proj1 f₂ = (g, u)).filter fun f₂ => f₂ oSlot = v).card : ℝ) ≤
                C_sp * B ^ rSuf / ((n : ℝ) ^ 2) := fun v _ => by
            set b := if i₂.1 = 2 * t₂ + 1 then v else u
            let projS : (Fin 37 → Fin n × Fin n) → (Fin (2 * rSuf + 1) → Fin n × Fin n) :=
              fun f₂ k => f₂ ⟨2 * (t₂ + 1) + k.1, by omega⟩
            have hInjS : Set.InjOn projS (((F.filter fun f₂ => proj1 f₂ = (g, u)).filter fun f₂ => f₂ oSlot = v) : Set _) := by
              intro f₁ hf₁ f₂ hf₂ hEq
              have hP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
              have hP2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
              have hO1 := (Finset.mem_filter.mp hf₁).2; have hO2 := (Finset.mem_filter.mp hf₂).2
              funext k
              by_cases hk : k.1 < 2 * t₂ + 1
              · exact (congrFun (congrArg Prod.fst hP1) ⟨k.1, hk⟩).trans (congrFun (congrArg Prod.fst hP2) ⟨k.1, hk⟩).symm
              · by_cases hk2 : k.1 < 2 * (t₂ + 1)
                · by_cases hkI : k = i₂
                  · rw [hkI]; exact (congrArg Prod.snd hP1).trans (congrArg Prod.snd hP2).symm
                  · have hkNeI : k.1 ≠ i₂.1 := fun h => hkI (Fin.ext h)
                    have hkO : k = oSlot := Fin.ext (by dsimp only [oSlot]; split_ifs <;> dsimp only <;> omega)
                    rw [hkO]; exact hO1.trans hO2.symm
                · have hS := congrFun hEq ⟨k.1 - 2 * (t₂ + 1), by omega⟩
                  simpa [projS, show 2 * (t₂ + 1) + (k.1 - 2 * (t₂ + 1)) = k.1 by omega] using hS
            have hImgS : (((F.filter fun f₂ => proj1 f₂ = (g, u)).filter fun f₂ => f₂ oSlot = v).image projS) ⊆
                Finset.univ.filter (IsStripPolyGeoPath p.R0 ((n : ℝ) ^ p.eta1) P_vS P_mS b w) := by
              intro h hh; rcases Finset.mem_image.mp hh with ⟨f₂, hf₂, rfl⟩
              rcases Finset.mem_filter.mp hf₂ with ⟨hfP1, hfO⟩
              rcases Finset.mem_filter.mp hfP1 with ⟨hfF, hfP⟩
              rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2 with ⟨hInj, _, hEnd, hPv, hPm, hR0, hT, hDist⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun a₁ a₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega),
                ?_, by simpa [projS, show 2 * (t₂ + 1) + 2 * rSuf = 36 by omega] using hEnd,
                fun j => by simpa [projS, P_vS, show 2 * (t₂ + 1) + 2 * (j.1 + 1) = 2 * (t₂ + 1 + j.1 + 1) by omega] using hPv ⟨t₂ + 1 + j.1, by omega⟩,
                fun j => by simpa [projS, P_mS, show 2 * (t₂ + 1) + (2 * j.1 + 1) = 2 * (t₂ + 1 + j.1) + 1 by omega] using hPm ⟨t₂ + 1 + j.1, by omega⟩,
                fun a₁ a₂ hNe _ => hR0 ⟨2 * (t₂ + 1) + a₁.1, by omega⟩ ⟨2 * (t₂ + 1) + a₂.1, by omega⟩
                  (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  (by intro ⟨hA, hB⟩; dsimp at hA hB; have : a₁.1 ≠ a₂.1 := fun h => hNe (Fin.ext h); omega),
                fun j => by simpa [projS, show 2 * (t₂ + 1) + 2 * j.1 = 2 * (t₂ + 1 + j.1) by omega,
                  show 2 * (t₂ + 1) + (2 * j.1 + 1) = 2 * (t₂ + 1 + j.1) + 1 by omega,
                  show 2 * (t₂ + 1) + (2 * j.1 + 2) = 2 * (t₂ + 1 + j.1) + 2 by omega] using hT ⟨t₂ + 1 + j.1, by omega⟩,
                fun j₁ j₂ hNe => by
                  simpa [projS, show 2 * (t₂ + 1) + 2 * j₁.1 = 2 * (t₂ + 1 + j₁.1) by omega,
                    show 2 * (t₂ + 1) + (2 * j₁.1 + 2) = 2 * (t₂ + 1 + j₁.1) + 2 by omega,
                    show 2 * (t₂ + 1) + 2 * j₂.1 = 2 * (t₂ + 1 + j₂.1) by omega,
                    show 2 * (t₂ + 1) + (2 * j₂.1 + 2) = 2 * (t₂ + 1 + j₂.1) + 2 by omega] using
                    hDist ⟨t₂ + 1 + j₁.1, by omega⟩ ⟨t₂ + 1 + j₂.1, by omega⟩
                      (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
              dsimp only [projS, b]; split_ifs with h1
              · have hSlot : (⟨2 * (t₂ + 1) + 0, by omega⟩ : Fin 37) = oSlot :=
                  Fin.ext (by dsimp only [oSlot]; rw [if_pos h1]; dsimp only; omega)
                rw [hSlot]; exact hfO
              · have hSlot : (⟨2 * (t₂ + 1) + 0, by omega⟩ : Fin 37) = i₂ :=
                  Fin.ext (by dsimp only; omega)
                rw [hSlot]; exact congrArg Prod.snd hfP
            rw [← Finset.card_image_of_injOn hInjS]
            exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgS)) (hSpUp rSuf hrSuf8 hrSuf18 P_vS P_mS b w)
          have hDec2 : ((F.filter fun f₂ => proj1 f₂ = (g, u)).card : ℝ) =
              ∑ v ∈ primLinePts a u, (((F.filter fun f₂ => proj1 f₂ = (g, u)).filter fun f₂ => f₂ oSlot = v).card : ℝ) := by
            exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun f₂ : Fin 37 → Fin n × Fin n => f₂ oSlot) hMaps2)
          rw [hDec2]
          calc _ ≤ ((primLinePts a u).card : ℝ) * (C_sp * B ^ rSuf / ((n : ℝ) ^ 2)) := by
                  calc _ ≤ ∑ _v ∈ primLinePts a u, _ := Finset.sum_le_sum hFib2
                    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (3 * (n : ℝ) / (RB2 : ℝ)) * (C_sp * B ^ rSuf / ((n : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_right (hLineCard hau hHt) (by positivity)
      have hDec1 : (F.card : ℝ) = ∑ gu ∈ W_pre ×ˢ U_u0, ((F.filter fun f₂ => proj1 f₂ = gu).card : ℝ) := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := proj1) hMaps1)
      rw [hDec1]
      have hPow24 : (24 : ℝ) ^ t₂ ≤ (24 : ℝ) ^ 17 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hN2LeB : (n : ℝ) ^ 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg (n : ℝ)]
      calc _ ≤ (W_pre.card : ℝ) * (U_u0.card : ℝ) * ((3 * (n : ℝ) / (RB2 : ℝ)) * (C_sp * B ^ rSuf / ((n : ℝ) ^ 2))) := by
              calc _ ≤ ∑ _gu ∈ W_pre ×ˢ U_u0, _ := Finset.sum_le_sum hFib1
                _ = ((W_pre ×ˢ U_u0).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = _ := by rw [Finset.card_product, Nat.cast_mul]
        _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ t₂ * (((D : ℝ) + 1) * (n : ℝ)) *
              ((3 * (n : ℝ) / (RB2 : ℝ)) * (C_sp * B ^ rSuf / ((n : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (card_band3_walk_from_le hn3 hRB2 y) hUu0B (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = 3 * ((D : ℝ) + 1) * C_sp * (1 / (RB2 : ℝ)) *
              (((24 : ℝ) ^ t₂ * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ t₂) * ((n : ℝ) ^ 2) * B ^ rSuf / ((n : ℝ) ^ 2)) := by
              rw [show (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ t₂ = (24 : ℝ) ^ t₂ * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ t₂ by rw [← mul_pow]; congr 1; ring]; ring
        _ ≤ 3 * ((D : ℝ) + 1) * C_sp * (1 / (RB2 : ℝ)) * (((24 : ℝ) ^ 17 * B ^ t₂) * B * B ^ rSuf / ((n : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hPow24 (pow_le_pow_left₀ (by positivity) hLogB _) (by positivity) (by positivity)) hN2LeB (by positivity) (by positivity)) (by positivity)) (sq_nonneg _)) (by positivity)
        _ = 3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)) := by
              have hB18 : B ^ t₂ * B * B ^ rSuf = B ^ 18 := by rw [← pow_succ, ← pow_add, show t₂ + 1 + rSuf = 18 by omega]
              calc _ = 3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * ((B ^ t₂ * B * B ^ rSuf) / ((n : ℝ) ^ 2)) := by ring
                _ = _ := by rw [hB18]
    · -- Backward from `w`: let `s_back := if i₂.1 = 2 * t₂ + 1 then t₂ else t₂ + 1` (`9 ≤ s_back ≤ 17`, so `8 ≤ s_back`, and `17 - s_back ≥ 0`!)
      -- Actually split cleanly into `i₂.1 = 2 * t₂ + 1` (`s_back = t₂`, backward walk `17 - t₂` from `w`, `a = f₂(2*t₂)` on `primLinePts b u`, prefix `t₂ ≥ 9`)
      -- vs `i₂.1 = 2 * t₂ + 2` (`t₂ ≤ 16`, `s_back = t₂ + 1`, backward walk `16 - t₂` from `w`, `m = f₂(2*t₂+3)` on `primLinePts c u`, prefix `t₂ + 1 ≥ 10`)!
      set rPre : ℕ := if i₂.1 = 2 * t₂ + 1 then t₂ else t₂ + 1
      have hrPre8 : 8 ≤ rPre := by dsimp [rPre]; split_ifs <;> omega
      have hrPre17 : rPre ≤ 17 := by dsimp [rPre]; split_ifs <;> omega
      set kBack : ℕ := 17 - rPre
      have hkBackSum : rPre + 1 + kBack = 18 := by omega
      let P_vP : Fin (rPre - 1) → StripPoly := fun j => P_v18 ⟨j.1, by omega⟩
      let P_mP : Fin rPre → StripPoly := fun j => P_m18 ⟨j.1, by omega⟩
      let W_back := (Finset.univ : Finset (Fin (2 * kBack + 1) → Fin n × Fin n)).filter fun g =>
        g ⟨2 * kBack, by omega⟩ = w ∧ ∀ t : Fin kBack,
          g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 1, by omega⟩ ∧ g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          g ⟨2 * t.1 + 1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          Collinear (toZ (g ⟨2 * t.1, by omega⟩)) (toZ (g ⟨2 * t.1 + 1, by omega⟩)) (toZ (g ⟨2 * t.1 + 2, by omega⟩)) ∧
          RB2 < bdyLineHeight (g ⟨2 * t.1, by omega⟩, g ⟨2 * t.1 + 2, by omega⟩)
      let proj1 : (Fin 37 → Fin n × Fin n) → (Fin (2 * kBack + 1) → Fin n × Fin n) × (Fin n × Fin n) :=
        fun f₂ => (fun k => f₂ ⟨2 * (rPre + 1) + k.1, by omega⟩, f₂ i₂)
      have hMaps1 : ∀ f₂ ∈ F, proj1 f₂ ∈ W_back ×ˢ U_u0 := fun f₂ hf₂ => by
        rcases Finset.mem_filter.mp hf₂ with ⟨hfG, hHit⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hEnd, _, _, _, hT, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only [proj1]; rw [show (⟨2 * (rPre + 1) + 2 * kBack, by omega⟩ : Fin 37) = ⟨36, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hEnd, fun t => by
            have hTs := hT ⟨rPre + 1 + t.1, by omega⟩
            have hE0 : (⟨2 * (rPre + 1) + 2 * t.1, by omega⟩ : Fin 37) = ⟨2 * (rPre + 1 + t.1), by omega⟩ := Fin.ext (by dsimp only; omega)
            have hE1 : (⟨2 * (rPre + 1) + (2 * t.1 + 1), by omega⟩ : Fin 37) = ⟨2 * (rPre + 1 + t.1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hE2 : (⟨2 * (rPre + 1) + (2 * t.1 + 2), by omega⟩ : Fin 37) = ⟨2 * (rPre + 1 + t.1) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            dsimp only [proj1]; rw [hE0, hE1, hE2]
            exact ⟨fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
              fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
              fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
              hTs.1, (hRB2Iff _).mpr hTs.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [bdyLineHeight_symm]; exact hHit⟩⟩
      have hFib1 : ∀ gu ∈ W_back ×ˢ U_u0, ((F.filter fun f₂ => proj1 f₂ = gu).card : ℝ) ≤
          (3 * (n : ℝ) / (RB2 : ℝ)) * (C_sp * B ^ rPre / ((n : ℝ) ^ 2)) := fun ⟨g, u⟩ _ => by
        set c := g ⟨0, by omega⟩
        by_cases hE : (F.filter fun f₂ => proj1 f₂ = (g, u)) = ∅
        · rw [hE, Finset.card_empty, Nat.cast_zero]; positivity
        · obtain ⟨f₀, hf₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
          have hf0G := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₀).1).1).2
          have hf0C : f₀ ⟨2 * rPre + 2, by omega⟩ = c := by
            have hP0 : f₀ ⟨2 * (rPre + 1) + 0, by omega⟩ = c := congrFun (congrArg Prod.fst (Finset.mem_filter.mp hf₀).2) ⟨0, by omega⟩
            rw [show (⟨2 * rPre + 2, by omega⟩ : Fin 37) = ⟨2 * (rPre + 1) + 0, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hP0
          have hf0U : f₀ i₂ = u := congrArg Prod.snd (Finset.mem_filter.mp hf₀).2
          have hcu : c ≠ u := fun h => by
            have hiLt : i₂.1 < 2 * rPre + 2 := by dsimp [rPre]; split_ifs <;> omega
            have := congrArg Fin.val (hf0G.1 (hf0C.trans (h.trans hf0U.symm))); dsimp at this; omega
          have hHt : RB2 < bdyLineHeight (c, u) := by
            have hT := hf0G.2.2.2.2.2.2.1 ⟨rPre, by omega⟩
            have hGt : RB2 < bdyLineHeight (f₀ ⟨2 * rPre + 2, by omega⟩, f₀ ⟨2 * rPre, by omega⟩) := by
              rw [bdyLineHeight_symm]; exact (hRB2Iff _).mpr hT.2
            by_cases h1 : i₂.1 = 2 * t₂ + 1
            · have hiEq : i₂ = ⟨2 * rPre + 1, by omega⟩ := Fin.ext (by dsimp [rPre]; rw [if_pos h1]; exact h1)
              rw [hiEq] at hf0U
              have hNe0 : c ≠ f₀ ⟨2 * rPre, by omega⟩ := fun h => by
                have := congrArg Fin.val (hf0G.1 (hf0C.trans h)); dsimp at this; omega
              rw [bdyLineHeight_eq_of_collinear_ne hcu hNe0 (by have hC := (collinear_symm_123 hT.1).2.2.1; rw [hf0C, hf0U] at hC; exact hC), ← hf0C]
              exact hGt
            · have hiEq : i₂ = ⟨2 * rPre, by omega⟩ := Fin.ext (by dsimp [rPre]; rw [if_neg h1]; omega)
              rw [hiEq] at hf0U; rw [← hf0C, ← hf0U]; exact hGt
          let oSlot : Fin 37 := if i₂.1 = 2 * t₂ + 1 then ⟨2 * rPre, by omega⟩ else ⟨2 * rPre + 1, by omega⟩
          have hMaps2 : ∀ f₂ ∈ F.filter (fun f₂ => proj1 f₂ = (g, u)), f₂ oSlot ∈ primLinePts c u := fun f₂ hf₂ => by
            rcases Finset.mem_filter.mp hf₂ with ⟨hfF, hfP⟩
            have hC : f₂ ⟨2 * rPre + 2, by omega⟩ = c := by
              have hP0 : f₂ ⟨2 * (rPre + 1) + 0, by omega⟩ = c := congrFun (congrArg Prod.fst hfP) ⟨0, by omega⟩
              rw [show (⟨2 * rPre + 2, by omega⟩ : Fin 37) = ⟨2 * (rPre + 1) + 0, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hP0
            have hU : f₂ i₂ = u := congrArg Prod.snd hfP
            have hCol := ((Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2.2.2.2.2.2.2.1 ⟨rPre, by omega⟩).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_cases h1 : i₂.1 = 2 * t₂ + 1
            · have hiEq : i₂ = ⟨2 * rPre + 1, by omega⟩ := Fin.ext (by dsimp [rPre]; rw [if_pos h1]; exact h1)
              have hoEq : oSlot = ⟨2 * rPre, by omega⟩ := by dsimp [oSlot]; rw [if_pos h1]
              rw [hoEq]; rw [hiEq] at hU; rw [hC, hU] at hCol; exact (collinear_symm_123 hCol).2.2.1
            · have hiEq : i₂ = ⟨2 * rPre, by omega⟩ := Fin.ext (by dsimp [rPre]; rw [if_neg h1]; omega)
              have hoEq : oSlot = ⟨2 * rPre + 1, by omega⟩ := by dsimp [oSlot]; rw [if_neg h1]
              rw [hoEq]; rw [hiEq] at hU; rw [hC, hU] at hCol; exact (collinear_symm_123 hCol).2.2.2.2
          have hFib2 : ∀ v ∈ primLinePts c u,
              (((F.filter fun f₂ => proj1 f₂ = (g, u)).filter fun f₂ => f₂ oSlot = v).card : ℝ) ≤
                C_sp * B ^ rPre / ((n : ℝ) ^ 2) := fun v _ => by
            set a := if i₂.1 = 2 * t₂ + 1 then v else u
            let projP : (Fin 37 → Fin n × Fin n) → (Fin (2 * rPre + 1) → Fin n × Fin n) :=
              fun f₂ k => f₂ ⟨k.1, by omega⟩
            have hInjP : Set.InjOn projP (((F.filter fun f₂ => proj1 f₂ = (g, u)).filter fun f₂ => f₂ oSlot = v) : Set _) := by
              intro f₁ hf₁ f₂ hf₂ hEq
              have hP1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2
              have hP2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2
              have hO1 := (Finset.mem_filter.mp hf₁).2; have hO2 := (Finset.mem_filter.mp hf₂).2
              funext k
              by_cases hk : k.1 < 2 * rPre + 1
              · exact congrFun hEq ⟨k.1, hk⟩
              · by_cases hk1 : k.1 = 2 * rPre + 1
                · by_cases h1 : i₂.1 = 2 * t₂ + 1
                  · have hkI : k = i₂ := Fin.ext (by dsimp [rPre] at hk1; rw [if_pos h1] at hk1; omega)
                    rw [hkI]; exact (congrArg Prod.snd hP1).trans (congrArg Prod.snd hP2).symm
                  · have hkO : k = oSlot := Fin.ext (by dsimp [oSlot]; rw [if_neg h1]; exact hk1)
                    rw [hkO]; exact hO1.trans hO2.symm
                · have hB1 := congrFun (congrArg Prod.fst hP1) ⟨k.1 - 2 * (rPre + 1), by omega⟩
                  have hB2 := congrFun (congrArg Prod.fst hP2) ⟨k.1 - 2 * (rPre + 1), by omega⟩
                  have hB : f₁ ⟨2 * (rPre + 1) + (k.1 - 2 * (rPre + 1)), by omega⟩ = f₂ ⟨2 * (rPre + 1) + (k.1 - 2 * (rPre + 1)), by omega⟩ := hB1.trans hB2.symm
                  rw [show k = ⟨2 * (rPre + 1) + (k.1 - 2 * (rPre + 1)), by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hB
            have hImgP : (((F.filter fun f₂ => proj1 f₂ = (g, u)).filter fun f₂ => f₂ oSlot = v).image projP) ⊆
                Finset.univ.filter (IsStripPolyGeoPath p.R0 ((n : ℝ) ^ p.eta1) P_vP P_mP y a) := by
              intro h hh; rcases Finset.mem_image.mp hh with ⟨f₂, hf₂, rfl⟩
              rcases Finset.mem_filter.mp hf₂ with ⟨hfP1, hfO⟩
              rcases Finset.mem_filter.mp hfP1 with ⟨hfF, hfP⟩
              rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2 with ⟨hInj, h0, _, hPv, hPm, hR0, hT, hDist⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun a₁ a₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega),
                h0, ?_,
                fun j => hPv ⟨j.1, by omega⟩, fun j => hPm ⟨j.1, by omega⟩,
                fun a₁ a₂ hNe _ => hR0 ⟨a₁.1, by omega⟩ ⟨a₂.1, by omega⟩
                  (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
                  (by intro ⟨hA, hB⟩; dsimp at hA hB; have := a₁.2; have := a₂.2; have : a₁.1 ≠ a₂.1 := fun h => hNe (Fin.ext h); omega),
                fun j => hT ⟨j.1, by omega⟩,
                fun j₁ j₂ hNe => hDist ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
                  (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
              dsimp only [projP, a]; split_ifs with h1
              · rw [show (⟨2 * rPre, by omega⟩ : Fin 37) = oSlot from Fin.ext (by dsimp only [oSlot]; rw [if_pos h1])]; exact hfO
              · rw [show (⟨2 * rPre, by omega⟩ : Fin 37) = i₂ from Fin.ext (by dsimp only [rPre]; rw [if_neg h1]; omega)]; exact congrArg Prod.snd hfP
            rw [← Finset.card_image_of_injOn hInjP]
            exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgP)) (hSpUp rPre hrPre8 (by omega) P_vP P_mP y a)
          have hDec2 : ((F.filter fun f₂ => proj1 f₂ = (g, u)).card : ℝ) =
              ∑ v ∈ primLinePts c u, (((F.filter fun f₂ => proj1 f₂ = (g, u)).filter fun f₂ => f₂ oSlot = v).card : ℝ) := by
            exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun f₂ : Fin 37 → Fin n × Fin n => f₂ oSlot) hMaps2)
          rw [hDec2]
          calc _ ≤ ((primLinePts c u).card : ℝ) * (C_sp * B ^ rPre / ((n : ℝ) ^ 2)) := by
                  calc _ ≤ ∑ _v ∈ primLinePts c u, _ := Finset.sum_le_sum hFib2
                    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (3 * (n : ℝ) / (RB2 : ℝ)) * (C_sp * B ^ rPre / ((n : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_right (hLineCard hcu hHt) (by positivity)
      have hDec1 : (F.card : ℝ) = ∑ gu ∈ W_back ×ˢ U_u0, ((F.filter fun f₂ => proj1 f₂ = gu).card : ℝ) := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := proj1) hMaps1)
      rw [hDec1]
      have hPow24 : (24 : ℝ) ^ kBack ≤ (24 : ℝ) ^ 17 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hN2LeB : (n : ℝ) ^ 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg (n : ℝ)]
      calc _ ≤ (W_back.card : ℝ) * (U_u0.card : ℝ) * ((3 * (n : ℝ) / (RB2 : ℝ)) * (C_sp * B ^ rPre / ((n : ℝ) ^ 2))) := by
              calc _ ≤ ∑ _gu ∈ W_back ×ˢ U_u0, _ := Finset.sum_le_sum hFib1
                _ = ((W_back ×ˢ U_u0).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = _ := by rw [Finset.card_product, Nat.cast_mul]
        _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ kBack * (((D : ℝ) + 1) * (n : ℝ)) *
              ((3 * (n : ℝ) / (RB2 : ℝ)) * (C_sp * B ^ rPre / ((n : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (card_band3_walk_to_le hn3 hRB2 w) hUu0B (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = 3 * ((D : ℝ) + 1) * C_sp * (1 / (RB2 : ℝ)) *
              (((24 : ℝ) ^ kBack * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ kBack) * ((n : ℝ) ^ 2) * B ^ rPre / ((n : ℝ) ^ 2)) := by
              rw [show (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ kBack = (24 : ℝ) ^ kBack * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ kBack by rw [← mul_pow]; congr 1; ring]; ring
        _ ≤ 3 * ((D : ℝ) + 1) * C_sp * (1 / (RB2 : ℝ)) * (((24 : ℝ) ^ 17 * B ^ kBack) * B * B ^ rPre / ((n : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hPow24 (pow_le_pow_left₀ (by positivity) hLogB _) (by positivity) (by positivity)) hN2LeB (by positivity) (by positivity)) (by positivity)) (sq_nonneg _)) (by positivity)
        _ = 3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)) := by
              have hB18 : B ^ kBack * B * B ^ rPre = B ^ 18 := by rw [← pow_succ, ← pow_add, show kBack + 1 + rPre = 18 by omega]
              calc _ = 3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * ((B ^ kBack * B * B ^ rPre) / ((n : ℝ) ^ 2)) := by ring
                _ = _ := by rw [hB18]
  -- Helper: for FIXED `y, w`, Band-3 line `(a₀, b₀)` with `a₀ ≠ b₀` and `RB2 < bdyLineHeight (a₀, b₀)`, and `t₂ : Fin 18`:
  -- bound `#{f₂ ∈ G₂(y, w) | Collinear a₀ b₀ (f₂ (2*t₂)) ∧ Collinear a₀ b₀ (f₂ (2*t₂+2))}` by `9 * 24^17 * C_sp / RB2 * (B^18 / n²)`!
  have hG2LineBd : ∀ (y w a₀ b₀ : Fin n × Fin n), a₀ ≠ b₀ → RB2 < bdyLineHeight (a₀, b₀) →
      ∀ t₂ : Fin 18,
        (((G₂ y w).filter fun f₂ =>
            Collinear (toZ a₀) (toZ b₀) (toZ (f₂ ⟨2 * t₂.1, by omega⟩)) ∧
            Collinear (toZ a₀) (toZ b₀) (toZ (f₂ ⟨2 * t₂.1 + 2, by omega⟩))).card : ℝ) ≤
          9 * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)) := fun y w a₀ b₀ hab0 hHt0 t₂ => by
    set F := (G₂ y w).filter fun f₂ =>
      Collinear (toZ a₀) (toZ b₀) (toZ (f₂ ⟨2 * t₂.1, by omega⟩)) ∧
      Collinear (toZ a₀) (toZ b₀) (toZ (f₂ ⟨2 * t₂.1 + 2, by omega⟩))
    have hMidCol : ∀ f₂ ∈ F, Collinear (toZ a₀) (toZ b₀) (toZ (f₂ ⟨2 * t₂.1 + 1, by omega⟩)) := fun f₂ hf₂ => by
      rcases Finset.mem_filter.mp hf₂ with ⟨hfG, hC0, hC2⟩
      have hG := (Finset.mem_filter.mp hfG).2
      have hNe : f₂ ⟨2 * t₂.1, by omega⟩ ≠ f₂ ⟨2 * t₂.1 + 2, by omega⟩ := fun h => by
        have := congrArg Fin.val (hG.1 h); dsimp at this; omega
      have hTri := (hG.2.2.2.2.2.2.1 t₂).1
      exact stkP3_stk_collinear_replace_end (fun h => hab0 (toZ_injective h)) (fun h => hNe (toZ_injective h))
        hC0 hC2 (collinear_symm_123 hTri).2.1
    have hL0B := hLineCard hab0 hHt0
    have hL0Sq : ((primLinePts a₀ b₀).card : ℝ) * ((primLinePts a₀ b₀).card : ℝ) ≤ 9 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) := by
      have h1 : (3 * (n : ℝ) / (RB2 : ℝ)) * (3 * (n : ℝ) / (RB2 : ℝ)) ≤ 9 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) := by
        have hInv : (1 : ℝ) / (RB2 : ℝ) ^ 2 ≤ 1 / (RB2 : ℝ) := one_div_le_one_div_of_le hRB2Pos (by nlinarith)
        calc (3 * (n : ℝ) / (RB2 : ℝ)) * (3 * (n : ℝ) / (RB2 : ℝ)) = 9 * (1 / (RB2 : ℝ) ^ 2) * ((n : ℝ) ^ 2) := by ring
          _ ≤ 9 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2) := by nlinarith [sq_nonneg (n : ℝ)]
      exact le_trans (mul_le_mul hL0B hL0B (Nat.cast_nonneg _) (by positivity)) h1
    have hN2LeB : (n : ℝ) ^ 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg (n : ℝ)]
    by_cases htLe8 : t₂.1 ≤ 8
    · set rSuf : ℕ := 17 - t₂.1
      let P_vS : Fin (rSuf - 1) → StripPoly := fun j => P_v18 ⟨t₂.1 + 1 + j.1, by omega⟩
      let P_mS : Fin rSuf → StripPoly := fun j => P_m18 ⟨t₂.1 + 1 + j.1, by omega⟩
      let W_pre := (Finset.univ : Finset (Fin (2 * t₂.1 + 1) → Fin n × Fin n)).filter fun g =>
        g ⟨0, by omega⟩ = y ∧ ∀ t : Fin t₂.1,
          g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 1, by omega⟩ ∧ g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          g ⟨2 * t.1 + 1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          Collinear (toZ (g ⟨2 * t.1, by omega⟩)) (toZ (g ⟨2 * t.1 + 1, by omega⟩)) (toZ (g ⟨2 * t.1 + 2, by omega⟩)) ∧
          RB2 < bdyLineHeight (g ⟨2 * t.1, by omega⟩, g ⟨2 * t.1 + 2, by omega⟩)
      let proj1 : (Fin 37 → Fin n × Fin n) → (Fin (2 * t₂.1 + 1) → Fin n × Fin n) × ((Fin n × Fin n) × (Fin n × Fin n)) :=
        fun f₂ => (fun k => f₂ ⟨k.1, by omega⟩, (f₂ ⟨2 * t₂.1 + 1, by omega⟩, f₂ ⟨2 * t₂.1 + 2, by omega⟩))
      have hMaps1 : ∀ f₂ ∈ F, proj1 f₂ ∈ W_pre ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀) := fun f₂ hf₂ => by
        have hM := hMidCol f₂ hf₂
        rcases Finset.mem_filter.mp hf₂ with ⟨hfG, _, hC2⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, h0, _, _, _, _, hT, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun t =>
          ⟨fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
           fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
           fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
           (hT ⟨t.1, by omega⟩).1, (hRB2Iff _).mpr (hT ⟨t.1, by omega⟩).2⟩⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC2⟩⟩⟩
      have hFib1 : ∀ p1 ∈ W_pre ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀),
          ((F.filter fun f₂ => proj1 f₂ = p1).card : ℝ) ≤ C_sp * B ^ rSuf / ((n : ℝ) ^ 2) := fun ⟨g, m, b⟩ _ => by
        let projS : (Fin 37 → Fin n × Fin n) → (Fin (2 * rSuf + 1) → Fin n × Fin n) :=
          fun f₂ k => f₂ ⟨2 * (t₂.1 + 1) + k.1, by omega⟩
        have hInjS : Set.InjOn projS (F.filter fun f₂ => proj1 f₂ = (g, m, b) : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
          have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
          funext k
          by_cases hk : k.1 < 2 * t₂.1 + 1
          · exact (congrFun (congrArg Prod.fst hP1) ⟨k.1, hk⟩).trans (congrFun (congrArg Prod.fst hP2) ⟨k.1, hk⟩).symm
          · by_cases hk1 : k.1 = 2 * t₂.1 + 1
            · rw [show k = ⟨2 * t₂.1 + 1, by omega⟩ from Fin.ext hk1]
              exact (congrArg (fun p => p.2.1) hP1).trans (congrArg (fun p => p.2.1) hP2).symm
            · have hS := congrFun hEq ⟨k.1 - 2 * (t₂.1 + 1), by omega⟩
              simpa [projS, show 2 * (t₂.1 + 1) + (k.1 - 2 * (t₂.1 + 1)) = k.1 by omega] using hS
        have hImgS : (F.filter fun f₂ => proj1 f₂ = (g, m, b)).image projS ⊆
            Finset.univ.filter (IsStripPolyGeoPath p.R0 ((n : ℝ) ^ p.eta1) P_vS P_mS b w) := by
          intro h hh; rcases Finset.mem_image.mp hh with ⟨f₂, hf₂, rfl⟩
          rcases Finset.mem_filter.mp hf₂ with ⟨hfF, hfP⟩
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2 with ⟨hInj, _, hEnd, hPv, hPm, hR0, hT, hDist⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun a₁ a₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega),
            by simpa [projS, show 2 * (t₂.1 + 1) + 0 = 2 * t₂.1 + 2 by omega] using congrArg (fun p => p.2.2) hfP,
            by simpa [projS, show 2 * (t₂.1 + 1) + 2 * rSuf = 36 by omega] using hEnd,
            fun j => by simpa [projS, P_vS, show 2 * (t₂.1 + 1) + 2 * (j.1 + 1) = 2 * (t₂.1 + 1 + j.1 + 1) by omega] using hPv ⟨t₂.1 + 1 + j.1, by omega⟩,
            fun j => by simpa [projS, P_mS, show 2 * (t₂.1 + 1) + (2 * j.1 + 1) = 2 * (t₂.1 + 1 + j.1) + 1 by omega] using hPm ⟨t₂.1 + 1 + j.1, by omega⟩,
            fun a₁ a₂ hNe _ => hR0 ⟨2 * (t₂.1 + 1) + a₁.1, by omega⟩ ⟨2 * (t₂.1 + 1) + a₂.1, by omega⟩
              (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (by intro ⟨hA, hB⟩; dsimp at hA hB; have : a₁.1 ≠ a₂.1 := fun h => hNe (Fin.ext h); omega),
            fun j => by simpa [projS, show 2 * (t₂.1 + 1) + 2 * j.1 = 2 * (t₂.1 + 1 + j.1) by omega,
              show 2 * (t₂.1 + 1) + (2 * j.1 + 1) = 2 * (t₂.1 + 1 + j.1) + 1 by omega,
              show 2 * (t₂.1 + 1) + (2 * j.1 + 2) = 2 * (t₂.1 + 1 + j.1) + 2 by omega] using hT ⟨t₂.1 + 1 + j.1, by omega⟩,
            fun j₁ j₂ hNe => by
              simpa [projS, show 2 * (t₂.1 + 1) + 2 * j₁.1 = 2 * (t₂.1 + 1 + j₁.1) by omega,
                show 2 * (t₂.1 + 1) + (2 * j₁.1 + 2) = 2 * (t₂.1 + 1 + j₁.1) + 2 by omega,
                show 2 * (t₂.1 + 1) + 2 * j₂.1 = 2 * (t₂.1 + 1 + j₂.1) by omega,
                show 2 * (t₂.1 + 1) + (2 * j₂.1 + 2) = 2 * (t₂.1 + 1 + j₂.1) + 2 by omega] using
                hDist ⟨t₂.1 + 1 + j₁.1, by omega⟩ ⟨t₂.1 + 1 + j₂.1, by omega⟩
                  (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
        rw [← Finset.card_image_of_injOn hInjS]
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgS)) (hSpUp rSuf (by omega) (by omega) P_vS P_mS b w)
      have hDec1 : (F.card : ℝ) = ∑ p1 ∈ W_pre ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀), ((F.filter fun f₂ => proj1 f₂ = p1).card : ℝ) := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := proj1) hMaps1)
      rw [hDec1]
      have hPow24 : (24 : ℝ) ^ t₂.1 ≤ (24 : ℝ) ^ 17 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc _ ≤ (W_pre.card : ℝ) * (((primLinePts a₀ b₀).card : ℝ) * ((primLinePts a₀ b₀).card : ℝ)) * (C_sp * B ^ rSuf / ((n : ℝ) ^ 2)) := by
              calc _ ≤ ∑ _p1 ∈ W_pre ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀), _ := Finset.sum_le_sum hFib1
                _ = ((W_pre ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀)).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = _ := by rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
        _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ t₂.1 * (9 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2)) * (C_sp * B ^ rSuf / ((n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (card_band3_walk_from_le hn3 hRB2 y) hL0Sq (by positivity) (by positivity)) (by positivity)
        _ ≤ ((24 : ℝ) ^ 17 * B ^ t₂.1) * (9 * (1 / (RB2 : ℝ)) * B) * (C_sp * B ^ rSuf / ((n : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (mul_le_mul_of_nonneg_left hN2LeB (by positivity)) (by positivity) (by positivity)) (by positivity)
              rw [show (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ t₂.1 = (24 : ℝ) ^ t₂.1 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ t₂.1 by rw [← mul_pow]; congr 1; ring]
              exact mul_le_mul hPow24 (pow_le_pow_left₀ (by positivity) hLogB _) (by positivity) (by positivity)
        _ = 9 * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)) := by
              have hB18 : B ^ t₂.1 * B * B ^ rSuf = B ^ 18 := by rw [← pow_succ, ← pow_add, show t₂.1 + 1 + rSuf = 18 by omega]
              calc _ = 9 * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * ((B ^ t₂.1 * B * B ^ rSuf) / ((n : ℝ) ^ 2)) := by ring
                _ = _ := by rw [hB18]
    · -- `t₂.1 ≥ 9`: backward `17 - t₂.1` triples from `w`, pick `(f₂(2*t₂), f₂(2*t₂+1)) ∈ primLinePts²`, prefix `t₂.1 ≥ 9 ≥ 8`!
      set kBack : ℕ := 17 - t₂.1
      let P_vP : Fin (t₂.1 - 1) → StripPoly := fun j => P_v18 ⟨j.1, by omega⟩
      let P_mP : Fin t₂.1 → StripPoly := fun j => P_m18 ⟨j.1, by omega⟩
      let W_back := (Finset.univ : Finset (Fin (2 * kBack + 1) → Fin n × Fin n)).filter fun g =>
        g ⟨2 * kBack, by omega⟩ = w ∧ ∀ t : Fin kBack,
          g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 1, by omega⟩ ∧ g ⟨2 * t.1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          g ⟨2 * t.1 + 1, by omega⟩ ≠ g ⟨2 * t.1 + 2, by omega⟩ ∧
          Collinear (toZ (g ⟨2 * t.1, by omega⟩)) (toZ (g ⟨2 * t.1 + 1, by omega⟩)) (toZ (g ⟨2 * t.1 + 2, by omega⟩)) ∧
          RB2 < bdyLineHeight (g ⟨2 * t.1, by omega⟩, g ⟨2 * t.1 + 2, by omega⟩)
      let proj1 : (Fin 37 → Fin n × Fin n) → (Fin (2 * kBack + 1) → Fin n × Fin n) × ((Fin n × Fin n) × (Fin n × Fin n)) :=
        fun f₂ => (fun k => f₂ ⟨2 * (t₂.1 + 1) + k.1, by omega⟩, (f₂ ⟨2 * t₂.1, by omega⟩, f₂ ⟨2 * t₂.1 + 1, by omega⟩))
      have hMaps1 : ∀ f₂ ∈ F, proj1 f₂ ∈ W_back ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀) := fun f₂ hf₂ => by
        have hM := hMidCol f₂ hf₂
        rcases Finset.mem_filter.mp hf₂ with ⟨hfG, hC0, _⟩
        rcases (Finset.mem_filter.mp hfG).2 with ⟨hInj, _, hEnd, _, _, _, hT, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only [proj1]; rw [show (⟨2 * (t₂.1 + 1) + 2 * kBack, by omega⟩ : Fin 37) = ⟨36, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hEnd, fun t => by
            have hTs := hT ⟨t₂.1 + 1 + t.1, by omega⟩
            have hE0 : (⟨2 * (t₂.1 + 1) + 2 * t.1, by omega⟩ : Fin 37) = ⟨2 * (t₂.1 + 1 + t.1), by omega⟩ := Fin.ext (by dsimp only; omega)
            have hE1 : (⟨2 * (t₂.1 + 1) + (2 * t.1 + 1), by omega⟩ : Fin 37) = ⟨2 * (t₂.1 + 1 + t.1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hE2 : (⟨2 * (t₂.1 + 1) + (2 * t.1 + 2), by omega⟩ : Fin 37) = ⟨2 * (t₂.1 + 1 + t.1) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            dsimp only [proj1]; rw [hE0, hE1, hE2]
            exact ⟨fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
              fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
              fun h => by have := congrArg Fin.val (hInj h); dsimp at this; omega,
              hTs.1, (hRB2Iff _).mpr hTs.2⟩⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩⟩⟩
      have hFib1 : ∀ p1 ∈ W_back ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀),
          ((F.filter fun f₂ => proj1 f₂ = p1).card : ℝ) ≤ C_sp * B ^ t₂.1 / ((n : ℝ) ^ 2) := fun ⟨g, a, m⟩ _ => by
        let projP : (Fin 37 → Fin n × Fin n) → (Fin (2 * t₂.1 + 1) → Fin n × Fin n) :=
          fun f₂ k => f₂ ⟨k.1, by omega⟩
        have hInjP : Set.InjOn projP (F.filter fun f₂ => proj1 f₂ = (g, a, m) : Set _) := fun f₁ hf₁ f₂ hf₂ hEq => by
          have hP1 := (Finset.mem_filter.mp hf₁).2; have hP2 := (Finset.mem_filter.mp hf₂).2
          funext k
          by_cases hk : k.1 < 2 * t₂.1 + 1
          · exact congrFun hEq ⟨k.1, hk⟩
          · by_cases hk1 : k.1 = 2 * t₂.1 + 1
            · rw [show k = ⟨2 * t₂.1 + 1, by omega⟩ from Fin.ext hk1]
              exact (congrArg (fun p => p.2.2) hP1).trans (congrArg (fun p => p.2.2) hP2).symm
            · have hB1 := congrFun (congrArg Prod.fst hP1) ⟨k.1 - 2 * (t₂.1 + 1), by omega⟩
              have hB2 := congrFun (congrArg Prod.fst hP2) ⟨k.1 - 2 * (t₂.1 + 1), by omega⟩
              have hB : f₁ ⟨2 * (t₂.1 + 1) + (k.1 - 2 * (t₂.1 + 1)), by omega⟩ = f₂ ⟨2 * (t₂.1 + 1) + (k.1 - 2 * (t₂.1 + 1)), by omega⟩ := hB1.trans hB2.symm
              rw [show k = ⟨2 * (t₂.1 + 1) + (k.1 - 2 * (t₂.1 + 1)), by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hB
        have hImgP : (F.filter fun f₂ => proj1 f₂ = (g, a, m)).image projP ⊆
            Finset.univ.filter (IsStripPolyGeoPath p.R0 ((n : ℝ) ^ p.eta1) P_vP P_mP y a) := by
          intro h hh; rcases Finset.mem_image.mp hh with ⟨f₂, hf₂, rfl⟩
          rcases Finset.mem_filter.mp hf₂ with ⟨hfF, hfP⟩
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hfF).1).2 with ⟨hInj, h0, _, hPv, hPm, hR0, hT, hDist⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun a₁ a₂ h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp at this; omega),
            h0, congrArg (fun p => p.2.1) hfP,
            fun j => hPv ⟨j.1, by omega⟩, fun j => hPm ⟨j.1, by omega⟩,
            fun a₁ a₂ hNe _ => hR0 ⟨a₁.1, by omega⟩ ⟨a₂.1, by omega⟩
              (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (by intro ⟨hA, hB⟩; dsimp at hA hB; have := a₁.2; have := a₂.2; have : a₁.1 ≠ a₂.1 := fun h => hNe (Fin.ext h); omega),
            fun j => hT ⟨j.1, by omega⟩,
            fun j₁ j₂ hNe => hDist ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩
              (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))⟩
        rw [← Finset.card_image_of_injOn hInjP]
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hImgP)) (hSpUp t₂.1 (by omega) (by omega) P_vP P_mP y a)
      have hDec1 : (F.card : ℝ) = ∑ p1 ∈ W_back ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀), ((F.filter fun f₂ => proj1 f₂ = p1).card : ℝ) := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := proj1) hMaps1)
      rw [hDec1]
      have hPow24 : (24 : ℝ) ^ kBack ≤ (24 : ℝ) ^ 17 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc _ ≤ (W_back.card : ℝ) * (((primLinePts a₀ b₀).card : ℝ) * ((primLinePts a₀ b₀).card : ℝ)) * (C_sp * B ^ t₂.1 / ((n : ℝ) ^ 2)) := by
              calc _ ≤ ∑ _p1 ∈ W_back ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀), _ := Finset.sum_le_sum hFib1
                _ = ((W_back ×ˢ (primLinePts a₀ b₀ ×ˢ primLinePts a₀ b₀)).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = _ := by rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
        _ ≤ (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ kBack * (9 * (1 / (RB2 : ℝ)) * ((n : ℝ) ^ 2)) * (C_sp * B ^ t₂.1 / ((n : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (card_band3_walk_to_le hn3 hRB2 w) hL0Sq (by positivity) (by positivity)) (by positivity)
        _ ≤ ((24 : ℝ) ^ 17 * B ^ kBack) * (9 * (1 / (RB2 : ℝ)) * B) * (C_sp * B ^ t₂.1 / ((n : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (mul_le_mul_of_nonneg_left hN2LeB (by positivity)) (by positivity) (by positivity)) (by positivity)
              rw [show (24 * ((n : ℝ) ^ 2) * Real.log (n : ℝ)) ^ kBack = (24 : ℝ) ^ kBack * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ^ kBack by rw [← mul_pow]; congr 1; ring]
              exact mul_le_mul hPow24 (pow_le_pow_left₀ (by positivity) hLogB _) (by positivity) (by positivity)
        _ = 9 * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)) := by
              have hB18 : B ^ kBack * B * B ^ t₂.1 = B ^ 18 := by rw [← pow_succ, ← pow_add, show kBack + 1 + t₂.1 = 18 by omega]
              calc _ = 9 * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * ((B ^ kBack * B * B ^ t₂.1) / ((n : ℝ) ^ 2)) := by ring
                _ = _ := by rw [hB18]
  -- Main gluing decomposition for ANY endpoint `w ≠ x` (`card(conResGeo(tier0 x w))` vs `∑ f₁ ∈ G₁, |G₂(f₁(2*L₁), w)|`)!
  set C_glue_half : ℝ :=
    (2 * L : ℝ) * 3 * ((D : ℝ) + 1) * C_sp * (24 : ℝ) ^ (L - 19) +
    (2 * L : ℝ) * 35 * (3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp) * (24 : ℝ) ^ (L - 18) +
    (L : ℝ) * 18 * (9 * (24 : ℝ) ^ 17 * C_sp) * (24 : ℝ) ^ (L - 18)
  have hGlueDecomp : ∀ w : Fin n × Fin n, x ≠ w →
      ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x w T_suf)).card : ℝ) ≤
        ∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) w).card : ℝ) ∧
      (∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) w).card : ℝ)) -
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x w T_suf)).card : ℝ) ≤
        (C_glue_half / (RB2 : ℝ)) * (B ^ L / ((n : ℝ) ^ 2)) := fun w hxw => by
    let CGeo : Finset (Fin (2 * L + 1) → Fin n × Fin n) := conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x w T_suf)
    let splitPre : (Fin (2 * L + 1) → Fin n × Fin n) → (Fin (2 * L₁ + 1) → Fin n × Fin n) :=
      fun f i => f ⟨i.1, by omega⟩
    let splitSuf : (Fin (2 * L + 1) → Fin n × Fin n) → (Fin 37 → Fin n × Fin n) :=
      fun f i => f ⟨2 * L₁ + i.1, by omega⟩
    let AllPairs := G₁.sigma fun f₁ => G₂ (f₁ ⟨2 * L₁, by omega⟩) w
    have hInjSplit : Set.InjOn (fun f => (⟨splitPre f, splitSuf f⟩ : Σ _ : Fin (2 * L₁ + 1) → Fin n × Fin n, Fin 37 → Fin n × Fin n)) (CGeo : Set _) := by
      intro f₁ _ f₂ _ hEq
      have h1 : splitPre f₁ = splitPre f₂ := congrArg Sigma.fst hEq
      have h2 : splitSuf f₁ = splitSuf f₂ := congrArg Sigma.snd hEq
      funext i
      by_cases hi : i.1 < 2 * L₁ + 1
      · exact congrFun h1 ⟨i.1, hi⟩
      · have hS := congrFun h2 ⟨i.1 - 2 * L₁, by omega⟩
        simpa [splitSuf, show 2 * L₁ + (i.1 - 2 * L₁) = i.1 by omega] using hS
    have hSplitMem : ∀ f ∈ CGeo, (⟨splitPre f, splitSuf f⟩ : Σ _ : Fin (2 * L₁ + 1) → Fin n × Fin n, Fin 37 → Fin n × Fin n) ∈ AllPairs := fun f hf => by
      rcases stkP3_mem_conResGeo_tier0_iff.mp hf with ⟨hInj, ⟨_, h0, hEnd⟩, hReg, hR0, hT, hDist⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp only at this; omega),
        by dsimp only [splitPre]; rw [show (⟨0, by omega⟩ : Fin (2 * L + 1)) = spineSlot (0 : Fin (L + 1)) from Fin.ext (by simp [spineSlot])]; exact h0,
        fun i hi1 => by
          have hR := hReg ⟨i.1, by omega⟩ (by intro hP; dsimp only at hP; rcases hP with hP | hP <;> omega)
          rwa [hMacReg ⟨i.1, by omega⟩ hi1 (by dsimp only; omega)] at hR,
        fun a b hNe => hR0 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
          (by intro ⟨hA, hB⟩; dsimp only at hA hB; have := a.2; have := b.2; have : a.1 ≠ b.1 := fun h => hNe (Fin.ext h); rcases hA with hA | hA <;> rcases hB with hB | hB <;> omega),
        fun t => ⟨(hT ⟨t.1, by omega⟩).1, (hT ⟨t.1, by omega⟩).2⟩,
        fun t₁ t₂ hNe => hDist ⟨t₁.1, by omega⟩ ⟨t₂.1, by omega⟩ (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a b h => Fin.ext (by have := congrArg Fin.val (hInj h); dsimp only at this; omega),
          by dsimp only [splitPre, splitSuf]; rfl,
          by dsimp only [splitSuf]; rw [show (⟨2 * L₁ + 36, by omega⟩ : Fin (2 * L + 1)) = spineSlot (Fin.last L) from Fin.ext (by simp [spineSlot, Fin.last]; omega)]; exact hEnd,
          fun j => by
            have hR := hReg ⟨2 * L₁ + 2 * (j.1 + 1), by omega⟩ (by intro hP; dsimp only at hP; rcases hP with hP | hP <;> omega)
            rw [hMacReg ⟨2 * L₁ + 2 * (j.1 + 1), by omega⟩ (by dsimp only; omega) (by dsimp only; omega), mem_paperRefinedCellPts_iff_stripPoly hn hM] at hR
            exact hR,
          fun j => by
            have hR := hReg ⟨2 * L₁ + 2 * j.1 + 1, by omega⟩ (by intro hP; dsimp only at hP; rcases hP with hP | hP <;> omega)
            rw [hMacReg ⟨2 * L₁ + 2 * j.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega), mem_paperRefinedCellPts_iff_stripPoly hn hM] at hR
            exact hR,
          fun a b hNe _ => hR0 ⟨2 * L₁ + a.1, by omega⟩ ⟨2 * L₁ + b.1, by omega⟩
            (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
            (by intro ⟨hA, hB⟩; dsimp only at hA hB; have := a.2; have := b.2; have : a.1 ≠ b.1 := fun h => hNe (Fin.ext h); rcases hA with hA | hA <;> rcases hB with hB | hB <;> omega),
          fun j => by
            have hTj := hT ⟨L₁ + j.1, by omega⟩
            have hE0 : (⟨2 * L₁ + 2 * j.1, by omega⟩ : Fin (2 * L + 1)) = spineSlot (⟨L₁ + j.1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp [spineSlot]; omega)
            have hE1 : (⟨2 * L₁ + (2 * j.1 + 1), by omega⟩ : Fin (2 * L + 1)) = midSlot ⟨L₁ + j.1, by omega⟩ := Fin.ext (by simp [midSlot]; omega)
            have hE2 : (⟨2 * L₁ + (2 * j.1 + 2), by omega⟩ : Fin (2 * L + 1)) = spineSlot (⟨L₁ + j.1, by omega⟩ : Fin L).succ := Fin.ext (by simp [spineSlot]; omega)
            dsimp [splitSuf]; rw [hE0, hE1, hE2]; exact ⟨hTj.1, (hRB2Iff _).mp hTj.2⟩,
          fun j₁ j₂ hNe => by
            have hD := hDist ⟨L₁ + j₁.1, by omega⟩ ⟨L₁ + j₂.1, by omega⟩ (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
            have hE10 : (⟨2 * L₁ + 2 * j₁.1, by omega⟩ : Fin (2 * L + 1)) = spineSlot (⟨L₁ + j₁.1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp [spineSlot]; omega)
            have hE12 : (⟨2 * L₁ + (2 * j₁.1 + 2), by omega⟩ : Fin (2 * L + 1)) = spineSlot (⟨L₁ + j₁.1, by omega⟩ : Fin L).succ := Fin.ext (by simp [spineSlot]; omega)
            have hE20 : (⟨2 * L₁ + 2 * j₂.1, by omega⟩ : Fin (2 * L + 1)) = spineSlot (⟨L₁ + j₂.1, by omega⟩ : Fin L).castSucc := Fin.ext (by simp [spineSlot]; omega)
            have hE22 : (⟨2 * L₁ + (2 * j₂.1 + 2), by omega⟩ : Fin (2 * L + 1)) = spineSlot (⟨L₁ + j₂.1, by omega⟩ : Fin L).succ := Fin.ext (by simp [spineSlot]; omega)
            dsimp [splitSuf]; rw [hE10, hE12, hE20, hE22]; exact hD⟩⟩
    have hImgSub : CGeo.image (fun f => (⟨splitPre f, splitSuf f⟩ : Σ _ : Fin (2 * L₁ + 1) → Fin n × Fin n, Fin 37 → Fin n × Fin n)) ⊆ AllPairs := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩; exact hSplitMem f hf
    have hAllCard : (AllPairs.card : ℝ) = ∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) w).card : ℝ) := by
      exact_mod_cast Finset.card_sigma _ _
    have hUp : (CGeo.card : ℝ) ≤ ∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) w).card : ℝ) := by
      rw [← hAllCard, ← Finset.card_image_of_injOn hInjSplit]; exact_mod_cast Finset.card_le_card hImgSub
    -- Complement `AllPairs \ Img` satisfies at least one cross-gluing violation `(V1a)`, `(V1b)`, or `(V2)`!
    let BadSet := AllPairs.filter fun pr =>
      (∃ i₁ : Fin (2 * L₁ + 1), 1 ≤ i₁.1 ∧ bdyLineHeight (pr.1 i₁, w) ≤ p.R0) ∨
      (∃ i₁ : Fin (2 * L₁ + 1), i₁.1 < 2 * L₁ ∧ ∃ i₂ : Fin 37, 1 ≤ i₂.1 ∧ i₂.1 ≤ 35 ∧ bdyLineHeight (pr.1 i₁, pr.2 i₂) ≤ p.R0) ∨
      (∃ t₁ : Fin L₁, ∃ t₂ : Fin 18,
        Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1, by omega⟩)) ∧
        Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1 + 2, by omega⟩)))
    have hDiffSub : AllPairs \ CGeo.image (fun f => (⟨splitPre f, splitSuf f⟩ : Σ _ : Fin (2 * L₁ + 1) → Fin n × Fin n, Fin 37 → Fin n × Fin n)) ⊆ BadSet := by
      intro ⟨f₁, f₂⟩ hMem
      rcases Finset.mem_sdiff.mp hMem with ⟨hInAll, hNotImg⟩
      rcases Finset.mem_sigma.mp hInAll with ⟨hf1, hf2⟩
      by_contra hNotBad
      have hNB : ¬ ((∃ i₁ : Fin (2 * L₁ + 1), 1 ≤ i₁.1 ∧ bdyLineHeight (f₁ i₁, w) ≤ p.R0) ∨
          (∃ i₁ : Fin (2 * L₁ + 1), i₁.1 < 2 * L₁ ∧ ∃ i₂ : Fin 37, 1 ≤ i₂.1 ∧ i₂.1 ≤ 35 ∧ bdyLineHeight (f₁ i₁, f₂ i₂) ≤ p.R0) ∨
          (∃ t₁ : Fin L₁, ∃ t₂ : Fin 18,
            Collinear (toZ (f₁ ⟨2 * t₁.1, by omega⟩)) (toZ (f₁ ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (f₂ ⟨2 * t₂.1, by omega⟩)) ∧
            Collinear (toZ (f₁ ⟨2 * t₁.1, by omega⟩)) (toZ (f₁ ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (f₂ ⟨2 * t₂.1 + 2, by omega⟩)))) :=
        fun h => hNotBad (Finset.mem_filter.mpr ⟨hInAll, h⟩)
      push Not at hNB
      rcases hNB with ⟨hNoV1a, hNoV1b, hNoV2⟩
      rcases (Finset.mem_filter.mp hf1).2 with ⟨hInj1, h01, hReg1, hR01, hT1, hD1⟩
      rcases (Finset.mem_filter.mp hf2).2 with ⟨hInj2, h02, hEnd2, hPv2, hPm2, hR02, hT2, hD2⟩
      dsimp only at hInj1 h01 hReg1 hR01 hT1 hD1 hInj2 h02 hEnd2 hPv2 hPm2 hR02 hT2 hD2
      let f : Fin (2 * L + 1) → Fin n × Fin n := fun i =>
        if hi : i.1 ≤ 2 * L₁ then f₁ ⟨i.1, by omega⟩ else f₂ ⟨i.1 - 2 * L₁, by omega⟩
      have hfPre : splitPre f = f₁ := by funext i; dsimp [splitPre, f]; rw [dif_pos (by omega)]
      have hfSuf : splitSuf f = f₂ := by
        funext i; dsimp [splitSuf, f]
        by_cases hi : i.1 = 0
        · rw [dif_pos (by omega), show (⟨2 * L₁ + i.1, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * L₁, by omega⟩ from Fin.ext (by dsimp; omega),
            show i = ⟨0, by omega⟩ from Fin.ext hi]; exact h02.symm
        · rw [dif_neg (by omega), show (⟨2 * L₁ + i.1 - 2 * L₁, by omega⟩ : Fin 37) = i from Fin.ext (by dsimp; omega)]
      have hCrossR0 : ∀ (a b : Fin (2 * L + 1)), a.1 < 2 * L₁ → 2 * L₁ < b.1 → ¬ (a.1 = 0 ∧ b.1 = 2 * L) →
          p.R0 < bdyLineHeight (f a, f b) := fun a b ha hb hNotEnds => by
        dsimp [f]; rw [dif_pos ha.le, dif_neg (by omega)]
        by_cases hbEnd : b.1 = 2 * L
        · have ha1 : 1 ≤ a.1 := by omega
          have hFb : f₂ ⟨b.1 - 2 * L₁, by omega⟩ = w := by
            rw [show (⟨b.1 - 2 * L₁, by omega⟩ : Fin 37) = ⟨36, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hEnd2
          rw [hFb]; exact hNoV1a ⟨a.1, by omega⟩ ha1
        · exact hNoV1b ⟨a.1, by omega⟩ ha ⟨b.1 - 2 * L₁, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hfInCGeo : f ∈ CGeo := by
        refine stkP3_mem_conResGeo_tier0_iff.mpr ⟨?_, ⟨hxw, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · -- Injective:
          intro a b hEq
          by_cases ha : a.1 ≤ 2 * L₁ <;> by_cases hb : b.1 ≤ 2 * L₁
          · dsimp [f] at hEq; rw [dif_pos ha, dif_pos hb] at hEq
            exact Fin.ext (by have := congrArg Fin.val (hInj1 hEq); dsimp at this; omega)
          · by_cases ha2 : a.1 = 2 * L₁
            · have h20 : f a = f₂ ⟨0, by omega⟩ := by
                dsimp only [f]; rw [dif_pos ha, show (⟨a.1, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * L₁, by omega⟩ from Fin.ext ha2]; exact h02.symm
              have h2b : f b = f₂ ⟨b.1 - 2 * L₁, by omega⟩ := by dsimp [f]; rw [dif_neg hb]
              have := congrArg Fin.val (hInj2 (h20.symm.trans (hEq.trans h2b))); dsimp at this; omega
            · by_cases hEnds : a.1 = 0 ∧ b.1 = 2 * L
              · dsimp [f] at hEq; rw [dif_pos ha, dif_neg hb] at hEq
                have hA : f₁ ⟨a.1, by omega⟩ = x := by rw [show (⟨a.1, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨0, by omega⟩ from Fin.ext hEnds.1]; exact h01
                have hB : f₂ ⟨b.1 - 2 * L₁, by omega⟩ = w := by rw [show (⟨b.1 - 2 * L₁, by omega⟩ : Fin 37) = ⟨36, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hEnd2
                exact (hxw (hA.symm.trans (hEq.trans hB))).elim
              · have hGt := hCrossR0 a b (by omega) (by omega) hEnds
                rw [hEq] at hGt; simp [bdyLineHeight, primVec, rInfVec] at hGt
          · by_cases hb2 : b.1 = 2 * L₁
            · have h20 : f b = f₂ ⟨0, by omega⟩ := by
                dsimp only [f]; rw [dif_pos hb, show (⟨b.1, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * L₁, by omega⟩ from Fin.ext hb2]; exact h02.symm
              have h2a : f a = f₂ ⟨a.1 - 2 * L₁, by omega⟩ := by dsimp [f]; rw [dif_neg ha]
              have := congrArg Fin.val (hInj2 (h20.symm.trans (hEq.symm.trans h2a))); dsimp at this; omega
            · by_cases hEnds : b.1 = 0 ∧ a.1 = 2 * L
              · dsimp [f] at hEq; rw [dif_neg ha, dif_pos hb] at hEq
                have hB : f₁ ⟨b.1, by omega⟩ = x := by rw [show (⟨b.1, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨0, by omega⟩ from Fin.ext hEnds.1]; exact h01
                have hA : f₂ ⟨a.1 - 2 * L₁, by omega⟩ = w := by rw [show (⟨a.1 - 2 * L₁, by omega⟩ : Fin 37) = ⟨36, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hEnd2
                exact (hxw (hB.symm.trans (hEq.symm.trans hA))).elim
              · have hGt := hCrossR0 b a (by omega) (by omega) hEnds
                rw [hEq] at hGt; simp [bdyLineHeight, primVec, rInfVec] at hGt
          · dsimp [f] at hEq; rw [dif_neg ha, dif_neg hb] at hEq
            exact Fin.ext (by have := congrArg Fin.val (hInj2 hEq); dsimp at this; omega)
        · dsimp only [f]; rw [dif_pos (by simp [spineSlot])]; exact (congrArg f₁ (Fin.ext (by simp [spineSlot]))).trans h01
        · dsimp only [f]; rw [dif_neg (by simp [spineSlot, Fin.last]; omega)]; exact (congrArg f₂ (Fin.ext (by simp [spineSlot, Fin.last]; omega))).trans hEnd2
        · intro i hiNP
          have hi1 : 1 ≤ i.1 := by by_contra h; exact hiNP (Or.inl (by omega))
          have hi2 : i.1 < 2 * L := by by_contra h; exact hiNP (Or.inr (by omega))
          rw [hMacReg i hi1 hi2]
          by_cases hi : i.1 ≤ 2 * L₁
          · dsimp [f]; rw [dif_pos hi]; exact hReg1 ⟨i.1, by omega⟩ hi1
          · dsimp [f]; rw [dif_neg hi]; rw [mem_paperRefinedCellPts_iff_stripPoly hn hM]
            rcases Nat.even_or_odd (i.1 - 2 * L₁) with ⟨k, hk⟩ | ⟨k, hk⟩
            · have hk1 : 1 ≤ k := by omega
              have hP := hPv2 ⟨k - 1, by omega⟩
              dsimp only [P_v18] at hP
              rw [show (⟨2 * (k - 1 + 1), by omega⟩ : Fin 37) = ⟨i.1 - 2 * L₁, by omega⟩ from Fin.ext (by dsimp only; omega),
                  show (⟨2 * L₁ + 2 * (k - 1 + 1), by omega⟩ : Fin (2 * L + 1)) = i from Fin.ext (by dsimp only; omega)] at hP
              exact hP
            · have hP := hPm2 ⟨k, by omega⟩
              simpa [P_m18, show 2 * L₁ + 2 * k + 1 = i.1 by omega, show 2 * k + 1 = i.1 - 2 * L₁ by omega] using hP
        · intro a b hNe hNotP
          have hNE : ¬ ((a.1 = 0 ∨ a.1 = 2 * L) ∧ (b.1 = 0 ∨ b.1 = 2 * L)) := hNotP
          by_cases ha : a.1 ≤ 2 * L₁ <;> by_cases hb : b.1 ≤ 2 * L₁
          · dsimp [f]; rw [dif_pos ha, dif_pos hb]
            exact hR01 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          · by_cases ha2 : a.1 = 2 * L₁
            · by_cases hbEnd : b.1 = 2 * L
              · dsimp [f]; rw [dif_pos ha, dif_neg hb]
                have hB : f₂ ⟨b.1 - 2 * L₁, by omega⟩ = w := by rw [show (⟨b.1 - 2 * L₁, by omega⟩ : Fin 37) = ⟨36, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hEnd2
                rw [hB]; exact hNoV1a ⟨a.1, by omega⟩ (by dsimp only; omega)
              · have hFa : f a = f₂ ⟨0, by omega⟩ := by
                  dsimp only [f]; rw [dif_pos ha, show (⟨a.1, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * L₁, by omega⟩ from Fin.ext ha2]; exact h02.symm
                have hFb : f b = f₂ ⟨b.1 - 2 * L₁, by omega⟩ := by dsimp [f]; rw [dif_neg hb]
                rw [hFa, hFb]
                exact hR02 ⟨0, by omega⟩ ⟨b.1 - 2 * L₁, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (by intro ⟨_, h2⟩; dsimp at h2; omega)
            · exact hCrossR0 a b (by omega) (by omega) (fun ⟨hA, hB⟩ => hNE ⟨Or.inl hA, Or.inr hB⟩)
          · by_cases hb2 : b.1 = 2 * L₁
            · rw [bdyLineHeight_symm]
              by_cases haEnd : a.1 = 2 * L
              · dsimp [f]; rw [dif_pos hb, dif_neg ha]
                have hA : f₂ ⟨a.1 - 2 * L₁, by omega⟩ = w := by rw [show (⟨a.1 - 2 * L₁, by omega⟩ : Fin 37) = ⟨36, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hEnd2
                rw [hA]; exact hNoV1a ⟨b.1, by omega⟩ (by dsimp only; omega)
              · have hFb : f b = f₂ ⟨0, by omega⟩ := by
                  dsimp only [f]; rw [dif_pos hb, show (⟨b.1, by omega⟩ : Fin (2 * L₁ + 1)) = ⟨2 * L₁, by omega⟩ from Fin.ext hb2]; exact h02.symm
                have hFa : f a = f₂ ⟨a.1 - 2 * L₁, by omega⟩ := by dsimp [f]; rw [dif_neg ha]
                rw [hFb, hFa]
                exact hR02 ⟨0, by omega⟩ ⟨a.1 - 2 * L₁, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega) (by intro ⟨_, h2⟩; dsimp at h2; omega)
            · rw [bdyLineHeight_symm]; exact hCrossR0 b a (by omega) (by omega) (fun ⟨hB, hA⟩ => hNE ⟨Or.inr hA, Or.inl hB⟩)
          · dsimp [f]; rw [dif_neg ha, dif_neg hb]
            exact hR02 ⟨a.1 - 2 * L₁, by omega⟩ ⟨b.1 - 2 * L₁, by omega⟩
              (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
              (by intro ⟨hA, hB⟩; dsimp at hA hB; have := a.2; have := b.2; omega)
        · intro t
          by_cases ht : t.1 < L₁
          · have h1 := hT1 ⟨t.1, ht⟩
            dsimp [f, spineSlot, midSlot]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]; exact h1
          · have h2 := hT2 ⟨t.1 - L₁, by omega⟩
            have hE0 : f (spineSlot t.castSucc) = f₂ ⟨2 * (t.1 - L₁), by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t.1 - L₁), by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + 2 * (t.1 - L₁) = 2 * t.1 by omega] using hS
            have hE1 : f (midSlot t) = f₂ ⟨2 * (t.1 - L₁) + 1, by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t.1 - L₁) + 1, by omega⟩
              simpa [splitSuf, midSlot, show 2 * L₁ + (2 * (t.1 - L₁) + 1) = 2 * t.1 + 1 by omega] using hS
            have hE2 : f (spineSlot t.succ) = f₂ ⟨2 * (t.1 - L₁) + 2, by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t.1 - L₁) + 2, by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + (2 * (t.1 - L₁) + 2) = 2 * (t.1 + 1) by omega] using hS
            rw [hE0, hE1, hE2]; exact ⟨h2.1, (hRB2Iff _).mpr h2.2⟩
        · intro t₁ t₂ hNe
          by_cases h1 : t₁.1 < L₁ <;> by_cases h2 : t₂.1 < L₁
          · dsimp [f, spineSlot]; rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
            exact hD1 ⟨t₁.1, h1⟩ ⟨t₂.1, h2⟩ (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          · have hE20 : f (spineSlot t₂.castSucc) = f₂ ⟨2 * (t₂.1 - L₁), by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t₂.1 - L₁), by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + 2 * (t₂.1 - L₁) = 2 * t₂.1 by omega] using hS
            have hE22 : f (spineSlot t₂.succ) = f₂ ⟨2 * (t₂.1 - L₁) + 2, by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t₂.1 - L₁) + 2, by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + (2 * (t₂.1 - L₁) + 2) = 2 * (t₂.1 + 1) by omega] using hS
            rw [hE20, hE22]; dsimp [f, spineSlot]; rw [dif_pos (by omega), dif_pos (by omega)]
            by_cases hc0 : Collinear (toZ (f₁ ⟨2 * t₁.1, by omega⟩)) (toZ (f₁ ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (f₂ ⟨2 * (t₂.1 - L₁), by omega⟩))
            · exact Or.inr (hNoV2 ⟨t₁.1, h1⟩ ⟨t₂.1 - L₁, by omega⟩ hc0)
            · exact Or.inl hc0
          · -- Swap `t₁, t₂` symmetry via `collinear_trans_of_ne`:
            have hE10 : f (spineSlot t₁.castSucc) = f₂ ⟨2 * (t₁.1 - L₁), by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t₁.1 - L₁), by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + 2 * (t₁.1 - L₁) = 2 * t₁.1 by omega] using hS
            have hE12 : f (spineSlot t₁.succ) = f₂ ⟨2 * (t₁.1 - L₁) + 2, by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t₁.1 - L₁) + 2, by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + (2 * (t₁.1 - L₁) + 2) = 2 * (t₁.1 + 1) by omega] using hS
            rw [hE10, hE12]; dsimp [f, spineSlot]; rw [dif_pos (by omega), dif_pos (by omega)]
            by_contra hBoth; push Not at hBoth
            have hNe1 : f₂ ⟨2 * (t₁.1 - L₁), by omega⟩ ≠ f₂ ⟨2 * (t₁.1 - L₁) + 2, by omega⟩ := fun h => by
              have := congrArg Fin.val (hInj2 h); dsimp at this; omega
            have hNe2 : f₁ ⟨2 * t₂.1, by omega⟩ ≠ f₁ ⟨2 * t₂.1 + 2, by omega⟩ := fun h => by
              have := congrArg Fin.val (hInj1 h); dsimp at this; omega
            have hNe1Z : toZ (f₂ ⟨2 * (t₁.1 - L₁), by omega⟩) ≠ toZ (f₂ ⟨2 * (t₁.1 - L₁) + 2, by omega⟩) := fun h => hNe1 (toZ_injective h)
            have hColEq : ∀ a b c d : ℤ × ℤ, a ≠ b → Collinear a b c → Collinear a b d → Collinear c d a ∧ Collinear c d b := fun a b c d hab hc hd => by
              rw [collinear_iff_det2_eq_zero] at hc hd ⊢; unfold det2 at hc hd ⊢
              have hNeZ : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
                by_contra h; push Not at h; exact hab (Prod.ext (by omega) (by omega))
              constructor
              · rcases hNeZ with hx | hy
                · apply mul_left_cancel₀ hx; linear_combination (a.1 - d.1) * hc + (c.1 - a.1) * hd
                · apply mul_left_cancel₀ hy; linear_combination (a.2 - d.2) * hc + (c.2 - a.2) * hd
              · rcases hNeZ with hx | hy
                · apply mul_left_cancel₀ hx; linear_combination (b.1 - d.1) * hc + (c.1 - b.1) * hd
                · apply mul_left_cancel₀ hy; linear_combination (b.2 - d.2) * hc + (c.2 - b.2) * hd
            have hSw := hColEq _ _ _ _ hNe1Z hBoth.1 hBoth.2
            exact hNoV2 ⟨t₂.1, h2⟩ ⟨t₁.1 - L₁, by omega⟩ hSw.1 hSw.2
          · have hE10 : f (spineSlot t₁.castSucc) = f₂ ⟨2 * (t₁.1 - L₁), by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t₁.1 - L₁), by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + 2 * (t₁.1 - L₁) = 2 * t₁.1 by omega] using hS
            have hE12 : f (spineSlot t₁.succ) = f₂ ⟨2 * (t₁.1 - L₁) + 2, by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t₁.1 - L₁) + 2, by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + (2 * (t₁.1 - L₁) + 2) = 2 * (t₁.1 + 1) by omega] using hS
            have hE20 : f (spineSlot t₂.castSucc) = f₂ ⟨2 * (t₂.1 - L₁), by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t₂.1 - L₁), by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + 2 * (t₂.1 - L₁) = 2 * t₂.1 by omega] using hS
            have hE22 : f (spineSlot t₂.succ) = f₂ ⟨2 * (t₂.1 - L₁) + 2, by omega⟩ := by
              have hS := congrFun hfSuf ⟨2 * (t₂.1 - L₁) + 2, by omega⟩
              simpa [splitSuf, spineSlot, show 2 * L₁ + (2 * (t₂.1 - L₁) + 2) = 2 * (t₂.1 + 1) by omega] using hS
            rw [hE10, hE12, hE20, hE22]
            exact hD2 ⟨t₁.1 - L₁, by omega⟩ ⟨t₂.1 - L₁, by omega⟩ (fun h => hNe (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      exact hNotImg (Finset.mem_image.mpr ⟨f, hfInCGeo, by simp [hfPre, hfSuf]⟩)
    -- Bound `BadSet.card` by splitting into `(V1a)`, `(V1b)`, `(V2)`:
    have hBad1a : ((AllPairs.filter fun pr => ∃ i₁ : Fin (2 * L₁ + 1), 1 ≤ i₁.1 ∧ bdyLineHeight (pr.1 i₁, w) ≤ p.R0).card : ℝ) ≤
        ((2 * L : ℝ) * 3 * ((D : ℝ) + 1) * C_sp * (24 : ℝ) ^ (L - 19)) / (RB2 : ℝ) * (B ^ L / ((n : ℝ) ^ 2)) := by
      have hSub : (AllPairs.filter fun pr => ∃ i₁ : Fin (2 * L₁ + 1), 1 ≤ i₁.1 ∧ bdyLineHeight (pr.1 i₁, w) ≤ p.R0) ⊆
          (Finset.univ.filter fun i₁ : Fin (2 * L₁ + 1) => 1 ≤ i₁.1).biUnion fun i₁ =>
            (G₁.filter fun f₁ => bdyLineHeight (f₁ i₁, w) ≤ p.R0).sigma fun f₁ => G₂ (f₁ ⟨2 * L₁, by omega⟩) w := by
        intro ⟨f₁, f₂⟩ h; rcases Finset.mem_filter.mp h with ⟨hAll, i₁, hi1, hHit⟩
        rcases Finset.mem_sigma.mp hAll with ⟨hf1, hf2⟩
        exact Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hf1, hHit⟩, hf2⟩⟩
      have hCardI : ((Finset.univ.filter fun i₁ : Fin (2 * L₁ + 1) => 1 ≤ i₁.1).card : ℝ) ≤ (2 * L : ℝ) := by
        have : (Finset.univ.filter fun i₁ : Fin (2 * L₁ + 1) => 1 ≤ i₁.1).card ≤ 2 * L₁ := by
          have hS : (Finset.univ.filter fun i₁ : Fin (2 * L₁ + 1) => 1 ≤ i₁.1) ⊆ Finset.univ.erase ⟨0, by omega⟩ :=
            fun i hi => Finset.mem_erase.mpr ⟨fun h0 => by rw [h0] at hi; simp at hi, Finset.mem_univ _⟩
          exact le_trans (Finset.card_le_card hS) (by simp)
        exact_mod_cast le_trans this (by omega : 2 * L₁ ≤ 2 * L)
      calc _ ≤ ∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin (2 * L₁ + 1) => 1 ≤ i₁.1),
              ∑ f₁ ∈ G₁.filter (fun f₁ => bdyLineHeight (f₁ i₁, w) ≤ p.R0), ((G₂ (f₁ ⟨2 * L₁, by omega⟩) w).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hSub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => le_of_eq (Finset.card_sigma _ _)))
        _ ≤ ∑ i₁ ∈ Finset.univ.filter (fun i₁ : Fin (2 * L₁ + 1) => 1 ≤ i₁.1),
              (((G₁.filter fun f₁ => bdyLineHeight (f₁ i₁, w) ≤ p.R0).card : ℝ) * (C_sp * B ^ 18 / ((n : ℝ) ^ 2))) :=
            Finset.sum_le_sum fun i₁ _ => by
              calc _ ≤ ∑ _f₁ ∈ G₁.filter (fun f₁ => bdyLineHeight (f₁ i₁, w) ≤ p.R0), (C_sp * B ^ 18 / ((n : ℝ) ^ 2)) :=
                    Finset.sum_le_sum fun f₁ _ => hSpUp 18 (by omega) le_rfl P_v18 P_m18 (f₁ ⟨2 * L₁, by omega⟩) w
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.univ.filter fun i₁ : Fin (2 * L₁ + 1) => 1 ≤ i₁.1).card : ℝ) *
              ((3 * ((D : ℝ) + 1) * (1 / (RB2 : ℝ)) * (24 : ℝ) ^ (L₁ - 1) * B ^ L₁) * (C_sp * B ^ 18 / ((n : ℝ) ^ 2))) := by
            calc _ ≤ ∑ _i₁ ∈ Finset.univ.filter (fun i₁ : Fin (2 * L₁ + 1) => 1 ≤ i₁.1), _ :=
                  Finset.sum_le_sum fun i₁ hi₁ => mul_le_mul_of_nonneg_right (hG1HitBd w i₁ (Finset.mem_filter.mp hi₁).2) (by positivity)
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * L : ℝ) * ((3 * ((D : ℝ) + 1) * (1 / (RB2 : ℝ)) * (24 : ℝ) ^ (L₁ - 1) * B ^ L₁) * (C_sp * B ^ 18 / ((n : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_right hCardI (by positivity)
        _ = _ := by rw [show L₁ - 1 = L - 19 by omega, show B ^ L = B ^ L₁ * B ^ 18 by rw [← pow_add, hLSum]]; ring
    have hBad1b : ((AllPairs.filter fun pr => ∃ i₁ : Fin (2 * L₁ + 1), i₁.1 < 2 * L₁ ∧ ∃ i₂ : Fin 37, 1 ≤ i₂.1 ∧ i₂.1 ≤ 35 ∧ bdyLineHeight (pr.1 i₁, pr.2 i₂) ≤ p.R0).card : ℝ) ≤
        ((2 * L : ℝ) * 35 * (3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp) * (24 : ℝ) ^ (L - 18)) / (RB2 : ℝ) * (B ^ L / ((n : ℝ) ^ 2)) := by
      let I1 := (Finset.univ : Finset (Fin (2 * L₁ + 1))).filter fun i₁ => i₁.1 < 2 * L₁
      let I2 := (Finset.univ : Finset (Fin 37)).filter fun i₂ => 1 ≤ i₂.1 ∧ i₂.1 ≤ 35
      have hSub : (AllPairs.filter fun pr => ∃ i₁ : Fin (2 * L₁ + 1), i₁.1 < 2 * L₁ ∧ ∃ i₂ : Fin 37, 1 ≤ i₂.1 ∧ i₂.1 ≤ 35 ∧ bdyLineHeight (pr.1 i₁, pr.2 i₂) ≤ p.R0) ⊆
          (I1 ×ˢ I2).biUnion fun pI => G₁.sigma fun f₁ => (G₂ (f₁ ⟨2 * L₁, by omega⟩) w).filter fun f₂ => bdyLineHeight (f₁ pI.1, f₂ pI.2) ≤ p.R0 := by
        intro ⟨f₁, f₂⟩ h; rcases Finset.mem_filter.mp h with ⟨hAll, i₁, hi1, i₂, hi2a, hi2b, hHit⟩
        rcases Finset.mem_sigma.mp hAll with ⟨hf1, hf2⟩
        exact Finset.mem_biUnion.mpr ⟨(i₁, i₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2a, hi2b⟩⟩,
          Finset.mem_sigma.mpr ⟨hf1, Finset.mem_filter.mpr ⟨hf2, hHit⟩⟩⟩
      have hC1 : (I1.card : ℝ) ≤ (2 * L : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_univ I1) (by rw [Fintype.card_fin]; omega)
      have hC2 : (I2.card : ℝ) ≤ 35 := by
        have hS : I2 ⊆ (Finset.Icc 1 35).attach.image fun k => (⟨k.1, by have := (Finset.mem_Icc.mp k.2).2; omega⟩ : Fin 37) := by
          intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
          exact Finset.mem_image.mpr ⟨⟨i.1, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
        exact_mod_cast le_trans (Finset.card_le_card hS) (le_trans Finset.card_image_le (by simp))
      calc _ ≤ ∑ pI ∈ I1 ×ˢ I2, ∑ f₁ ∈ G₁, (((G₂ (f₁ ⟨2 * L₁, by omega⟩) w).filter fun f₂ => bdyLineHeight (f₁ pI.1, f₂ pI.2) ≤ p.R0).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hSub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => le_of_eq (Finset.card_sigma _ _)))
        _ ≤ ∑ _pI ∈ I1 ×ˢ I2, ((G₁.card : ℝ) * (3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)))) :=
            Finset.sum_le_sum fun pI hpI => by
              have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hpI).2).2
              calc _ ≤ ∑ _f₁ ∈ G₁, _ := Finset.sum_le_sum fun f₁ _ => hG2HitBd (f₁ ⟨2 * L₁, by omega⟩) w (f₁ pI.1) pI.2 h2.1 h2.2
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (I1.card : ℝ) * (I2.card : ℝ) * ((G₁.card : ℝ) * (3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)))) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
        _ ≤ (2 * L : ℝ) * 35 * (((24 : ℝ) ^ L₁ * B ^ L₁) * (3 * ((D : ℝ) + 1) * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)))) :=
            mul_le_mul (mul_le_mul hC1 hC2 (Nat.cast_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right hG1Card (by positivity)) (by positivity) (by positivity)
        _ = _ := by rw [show B ^ L = B ^ L₁ * B ^ 18 by rw [← pow_add, hLSum]]; ring
    have hBad2 : ((AllPairs.filter fun pr => ∃ t₁ : Fin L₁, ∃ t₂ : Fin 18,
          Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1, by omega⟩)) ∧
          Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1 + 2, by omega⟩))).card : ℝ) ≤
        ((L : ℝ) * 18 * (9 * (24 : ℝ) ^ 17 * C_sp) * (24 : ℝ) ^ (L - 18)) / (RB2 : ℝ) * (B ^ L / ((n : ℝ) ^ 2)) := by
      have hSub : (AllPairs.filter fun pr => ∃ t₁ : Fin L₁, ∃ t₂ : Fin 18,
            Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1, by omega⟩)) ∧
            Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1 + 2, by omega⟩))) ⊆
          (Finset.univ : Finset (Fin L₁ × Fin 18)).biUnion fun pT =>
            G₁.sigma fun f₁ => (G₂ (f₁ ⟨2 * L₁, by omega⟩) w).filter fun f₂ =>
              Collinear (toZ (f₁ ⟨2 * pT.1.1, by omega⟩)) (toZ (f₁ ⟨2 * pT.1.1 + 2, by omega⟩)) (toZ (f₂ ⟨2 * pT.2.1, by omega⟩)) ∧
              Collinear (toZ (f₁ ⟨2 * pT.1.1, by omega⟩)) (toZ (f₁ ⟨2 * pT.1.1 + 2, by omega⟩)) (toZ (f₂ ⟨2 * pT.2.1 + 2, by omega⟩)) := by
        intro ⟨f₁, f₂⟩ h; rcases Finset.mem_filter.mp h with ⟨hAll, t₁, t₂, hC1, hC2⟩
        rcases Finset.mem_sigma.mp hAll with ⟨hf1, hf2⟩
        exact Finset.mem_biUnion.mpr ⟨(t₁, t₂), Finset.mem_univ _, Finset.mem_sigma.mpr ⟨hf1, Finset.mem_filter.mpr ⟨hf2, hC1, hC2⟩⟩⟩
      calc _ ≤ ∑ pT : Fin L₁ × Fin 18, ∑ f₁ ∈ G₁,
              (((G₂ (f₁ ⟨2 * L₁, by omega⟩) w).filter fun f₂ =>
                Collinear (toZ (f₁ ⟨2 * pT.1.1, by omega⟩)) (toZ (f₁ ⟨2 * pT.1.1 + 2, by omega⟩)) (toZ (f₂ ⟨2 * pT.2.1, by omega⟩)) ∧
                Collinear (toZ (f₁ ⟨2 * pT.1.1, by omega⟩)) (toZ (f₁ ⟨2 * pT.1.1 + 2, by omega⟩)) (toZ (f₂ ⟨2 * pT.2.1 + 2, by omega⟩))).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hSub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => le_of_eq (Finset.card_sigma _ _)))
        _ ≤ ∑ _pT : Fin L₁ × Fin 18, ((G₁.card : ℝ) * (9 * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)))) :=
            Finset.sum_le_sum fun pT _ => by
              calc _ ≤ ∑ _f₁ ∈ G₁, _ := Finset.sum_le_sum fun f₁ hf₁ => by
                    have hG1' := (Finset.mem_filter.mp hf₁).2
                    exact hG2LineBd (f₁ ⟨2 * L₁, by omega⟩) w (f₁ ⟨2 * pT.1.1, by omega⟩) (f₁ ⟨2 * pT.1.1 + 2, by omega⟩)
                      (fun h => by have := congrArg Fin.val (hG1'.1 h); dsimp at this; omega) (hG1'.2.2.2.2.1 pT.1).2 pT.2
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (L₁ : ℝ) * 18 * ((G₁.card : ℝ) * (9 * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        _ ≤ (L : ℝ) * 18 * (((24 : ℝ) ^ L₁ * B ^ L₁) * (9 * (24 : ℝ) ^ 17 * C_sp * (1 / (RB2 : ℝ)) * (B ^ 18 / ((n : ℝ) ^ 2)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : L₁ ≤ L)) (by norm_num))
              (mul_le_mul_of_nonneg_right hG1Card (by positivity)) (by positivity) (by positivity)
        _ = _ := by rw [show B ^ L = B ^ L₁ * B ^ 18 by rw [← pow_add, hLSum]]; ring
    have hBadAll : (BadSet.card : ℝ) ≤ (C_glue_half / (RB2 : ℝ)) * (B ^ L / ((n : ℝ) ^ 2)) := by
      have hSubU : BadSet ⊆
          (AllPairs.filter fun pr => ∃ i₁ : Fin (2 * L₁ + 1), 1 ≤ i₁.1 ∧ bdyLineHeight (pr.1 i₁, w) ≤ p.R0) ∪
          ((AllPairs.filter fun pr => ∃ i₁ : Fin (2 * L₁ + 1), i₁.1 < 2 * L₁ ∧ ∃ i₂ : Fin 37, 1 ≤ i₂.1 ∧ i₂.1 ≤ 35 ∧ bdyLineHeight (pr.1 i₁, pr.2 i₂) ≤ p.R0) ∪
           (AllPairs.filter fun pr => ∃ t₁ : Fin L₁, ∃ t₂ : Fin 18,
             Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1, by omega⟩)) ∧
             Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1 + 2, by omega⟩)))) := by
        intro pr hpr; rcases Finset.mem_filter.mp hpr with ⟨hA, h1 | h2 | h3⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h3⟩))
      have hU : (BadSet.card : ℝ) ≤
          ((AllPairs.filter fun pr => ∃ i₁ : Fin (2 * L₁ + 1), 1 ≤ i₁.1 ∧ bdyLineHeight (pr.1 i₁, w) ≤ p.R0).card : ℝ) +
          ((AllPairs.filter fun pr => ∃ i₁ : Fin (2 * L₁ + 1), i₁.1 < 2 * L₁ ∧ ∃ i₂ : Fin 37, 1 ≤ i₂.1 ∧ i₂.1 ≤ 35 ∧ bdyLineHeight (pr.1 i₁, pr.2 i₂) ≤ p.R0).card : ℝ) +
          ((AllPairs.filter fun pr => ∃ t₁ : Fin L₁, ∃ t₂ : Fin 18,
             Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1, by omega⟩)) ∧
             Collinear (toZ (pr.1 ⟨2 * t₁.1, by omega⟩)) (toZ (pr.1 ⟨2 * t₁.1 + 2, by omega⟩)) (toZ (pr.2 ⟨2 * t₂.1 + 2, by omega⟩))).card : ℝ) := by
        have hUNat := le_trans (Finset.card_le_card hSubU) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add le_rfl (Finset.card_union_le _ _)))
        rw [← Nat.add_assoc] at hUNat
        exact_mod_cast hUNat
      exact le_trans (le_trans hU (add_le_add (add_le_add hBad1a hBad1b) hBad2)) (le_of_eq (by dsimp only [C_glue_half]; ring))
    have hDiffEq : (AllPairs.card : ℝ) - (CGeo.card : ℝ) =
        ((AllPairs \ CGeo.image (fun f => (⟨splitPre f, splitSuf f⟩ : Σ _ : Fin (2 * L₁ + 1) → Fin n × Fin n, Fin 37 → Fin n × Fin n))).card : ℝ) := by
      rw [← Finset.card_image_of_injOn hInjSplit, Finset.card_sdiff, Finset.inter_eq_left.mpr hImgSub, Nat.cast_sub (Finset.card_le_card hImgSub)]
    refine ⟨hUp, ?_⟩
    change (∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) w).card : ℝ)) - (CGeo.card : ℝ) ≤ _; rw [← hAllCard, hDiffEq]
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hDiffSub)) hBadAll
  -- (1) Upper bound for `z`:
  have hDecZ := hGlueDecomp z hxz
  have hDecZ' := hGlueDecomp z' hxz'
  have hUpFinal : ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z T_suf)).card : ℝ) ≤
      C_sp * (24 : ℝ) ^ L₁ * (B ^ L / ((n : ℝ) ^ 2)) := by
    calc _ ≤ ∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) z).card : ℝ) := hDecZ.1
      _ ≤ ∑ _f₁ ∈ G₁, (C_sp * B ^ 18 / ((n : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun f₁ _ => hSpUp 18 (by omega) le_rfl P_v18 P_m18 (f₁ ⟨2 * L₁, by omega⟩) z
      _ = (G₁.card : ℝ) * (C_sp * B ^ 18 / ((n : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((24 : ℝ) ^ L₁ * B ^ L₁) * (C_sp * B ^ 18 / ((n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hG1Card (by positivity)
      _ = C_sp * (24 : ℝ) ^ L₁ * (B ^ L / ((n : ℝ) ^ 2)) := by rw [show B ^ L = B ^ L₁ * B ^ 18 by rw [← pow_add, hLSum]]; ring
  -- (2) Difference bound `|∑_{f₁ ∈ G₁} (|G₂(y, z)| - |G₂(y, z')|)|`:
  have hSumDiff : |∑ f₁ ∈ G₁, (((G₂ (f₁ ⟨2 * L₁, by omega⟩) z).card : ℝ) - ((G₂ (f₁ ⟨2 * L₁, by omega⟩) z').card : ℝ))| ≤
      ((24 : ℝ) ^ L₁ * ε_arith + (6 * C_sp * (24 : ℝ) ^ (L - 19)) / (RB2 : ℝ)) * (B ^ L / ((n : ℝ) ^ 2)) := by
    let G₁_good := G₁.filter fun f₁ => f₁ ⟨2 * L₁, by omega⟩ ≠ z ∧ f₁ ⟨2 * L₁, by omega⟩ ≠ z'
    let G₁_ez := G₁.filter fun f₁ => f₁ ⟨2 * L₁, by omega⟩ = z
    let G₁_ez' := G₁.filter fun f₁ => f₁ ⟨2 * L₁, by omega⟩ = z'
    have hPerF1 : ∀ f₁ ∈ G₁, |((G₂ (f₁ ⟨2 * L₁, by omega⟩) z).card : ℝ) - ((G₂ (f₁ ⟨2 * L₁, by omega⟩) z').card : ℝ)| ≤
        (if f₁ ⟨2 * L₁, by omega⟩ ≠ z ∧ f₁ ⟨2 * L₁, by omega⟩ ≠ z' then ε_arith * (B ^ 18 / ((n : ℝ) ^ 2)) else 0) +
        (if f₁ ⟨2 * L₁, by omega⟩ = z then C_sp * (B ^ 18 / ((n : ℝ) ^ 2)) else 0) +
        (if f₁ ⟨2 * L₁, by omega⟩ = z' then C_sp * (B ^ 18 / ((n : ℝ) ^ 2)) else 0) := fun f₁ _ => by
      set y := f₁ ⟨2 * L₁, by omega⟩
      by_cases hyz : y = z
      · have hE0 : (G₂ y z).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun f₂ hf₂ => by
          have h := (Finset.mem_filter.mp hf₂).2
          have := congrArg Fin.val (h.1 (h.2.1.trans (hyz.trans h.2.2.1.symm))); dsimp at this; omega)
        rw [if_neg (by tauto), if_pos hyz, hE0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        have hUp' : ((G₂ y z').card : ℝ) ≤ C_sp * (B ^ 18 / ((n : ℝ) ^ 2)) := by
          simpa [G₂, stripPolyPathCount, B, mul_div_assoc] using hSpUp 18 (by omega) le_rfl P_v18 P_m18 y z'
        have hIf0 : 0 ≤ if y = z' then C_sp * (B ^ 18 / ((n : ℝ) ^ 2)) else 0 := by split_ifs <;> positivity
        linarith
      · by_cases hyz' : y = z'
        · have hE0 : (G₂ y z').card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun f₂ hf₂ => by
            have h := (Finset.mem_filter.mp hf₂).2
            have := congrArg Fin.val (h.1 (h.2.1.trans (hyz'.trans h.2.2.1.symm))); dsimp at this; omega)
          rw [if_neg (by tauto), if_neg hyz, if_pos hyz', hE0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
          have hUp' : ((G₂ y z).card : ℝ) ≤ C_sp * (B ^ 18 / ((n : ℝ) ^ 2)) := by
            simpa [G₂, stripPolyPathCount, B, mul_div_assoc] using hSpUp 18 (by omega) le_rfl P_v18 P_m18 y z
          linarith
        · rw [if_pos ⟨hyz, hyz'⟩, if_neg hyz, if_neg hyz', add_zero, add_zero]
          simpa [G₂, stripPolyPathCount, mul_div_assoc] using hP18 y hyz hyz'
    calc _ ≤ ∑ f₁ ∈ G₁, |((G₂ (f₁ ⟨2 * L₁, by omega⟩) z).card : ℝ) - ((G₂ (f₁ ⟨2 * L₁, by omega⟩) z').card : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ f₁ ∈ G₁, if f₁ ⟨2 * L₁, by omega⟩ ≠ z ∧ f₁ ⟨2 * L₁, by omega⟩ ≠ z' then ε_arith * (B ^ 18 / ((n : ℝ) ^ 2)) else 0) +
          (∑ f₁ ∈ G₁, if f₁ ⟨2 * L₁, by omega⟩ = z then C_sp * (B ^ 18 / ((n : ℝ) ^ 2)) else 0) +
          (∑ f₁ ∈ G₁, if f₁ ⟨2 * L₁, by omega⟩ = z' then C_sp * (B ^ 18 / ((n : ℝ) ^ 2)) else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hPerF1
      _ = (G₁_good.card : ℝ) * (ε_arith * (B ^ 18 / ((n : ℝ) ^ 2))) +
          (G₁_ez.card : ℝ) * (C_sp * (B ^ 18 / ((n : ℝ) ^ 2))) +
          (G₁_ez'.card : ℝ) * (C_sp * (B ^ 18 / ((n : ℝ) ^ 2))) := by
          dsimp only [G₁_good, G₁_ez, G₁_ez']
          rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
          simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((24 : ℝ) ^ L₁ * B ^ L₁) * (ε_arith * (B ^ 18 / ((n : ℝ) ^ 2))) +
          (3 * (1 / (RB2 : ℝ)) * (24 : ℝ) ^ (L₁ - 1) * B ^ L₁) * (C_sp * (B ^ 18 / ((n : ℝ) ^ 2))) +
          (3 * (1 / (RB2 : ℝ)) * (24 : ℝ) ^ (L₁ - 1) * B ^ L₁) * (C_sp * (B ^ 18 / ((n : ℝ) ^ 2))) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hG1Card) (by positivity))
            (mul_le_mul_of_nonneg_right (hG1EndEq z) (by positivity)))
            (mul_le_mul_of_nonneg_right (hG1EndEq z') (by positivity))
      _ = _ := by rw [show L₁ - 1 = L - 19 by omega, show B ^ L = B ^ L₁ * B ^ 18 by rw [← pow_add, hLSum]]; ring
  refine ⟨by simpa [B, mul_div_assoc] using hUpFinal, ?_⟩
  have hTri : |((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z T_suf)).card : ℝ) -
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z' T_suf)).card : ℝ)| ≤
      ((∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) z).card : ℝ)) -
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z T_suf)).card : ℝ)) +
      ((∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) z').card : ℝ)) -
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z' T_suf)).card : ℝ)) +
      |∑ f₁ ∈ G₁, (((G₂ (f₁ ⟨2 * L₁, by omega⟩) z).card : ℝ) - ((G₂ (f₁ ⟨2 * L₁, by omega⟩) z').card : ℝ))| := by
    rw [Finset.sum_sub_distrib]
    set A := ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z T_suf)).card : ℝ)
    set A' := ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z' T_suf)).card : ℝ)
    set S := ∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) z).card : ℝ)
    set S' := ∑ f₁ ∈ G₁, ((G₂ (f₁ ⟨2 * L₁, by omega⟩) z').card : ℝ)
    have h1 : A ≤ S := hDecZ.1; have h2 : A' ≤ S' := hDecZ'.1
    rw [abs_le]; constructor <;> linarith [(abs_le.mp (le_refl |S - S'|)).1, (abs_le.mp (le_refl |S - S'|)).2]
  have hSumB : |((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z T_suf)).card : ℝ) -
        ((conResGeo hn p.R0 M_dir RB2 R_bdy hm D₀ (ConResIdx.tier0 x z' T_suf)).card : ℝ)| ≤
      ((24 : ℝ) ^ (L - 18) * ε_arith + C_glue / (RB2 : ℝ)) * (B ^ L / ((n : ℝ) ^ 2)) := by
    have hEq : (C_glue_half / (RB2 : ℝ)) * (B ^ L / ((n : ℝ) ^ 2)) + (C_glue_half / (RB2 : ℝ)) * (B ^ L / ((n : ℝ) ^ 2)) +
        ((24 : ℝ) ^ L₁ * ε_arith + (6 * C_sp * (24 : ℝ) ^ (L - 19)) / (RB2 : ℝ)) * (B ^ L / ((n : ℝ) ^ 2)) =
        ((24 : ℝ) ^ (L - 18) * ε_arith + C_glue / (RB2 : ℝ)) * (B ^ L / ((n : ℝ) ^ 2)) := by
      dsimp [C_glue, C_glue_half, L₁]; ring
    linarith [hTri, hDecZ.2, hDecZ'.2, hSumDiff]
  simpa [B, mul_div_assoc] using hSumB

end NoThreeInLine.Closure
