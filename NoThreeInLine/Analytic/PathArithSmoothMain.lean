import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NoThreeInLine.Analytic.PathArithSmoothConcrete

/-!
# Concrete `P₁₈` Path Arithmetic-Progression Equidistribution (`PathArithSmoothMain`, Lemma 3.8(ii))

Completes the full unconditional concrete proof of **Lemma 3.8(ii)** (`exists_D0_path_arith_smooth_P18`)
uniformly over ANY finite family `ℱ : Finset StripPoly` directly on top of `PathArithSmoothConcrete`
and `PathArithSmoothKernel`, with **ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`**:

1. **Part 1 — `(C4)` Subsum Equality, Band-1 Subsum Sum & Midpoint Line-Band-1 Cap**:
   - `sum_U18_subsum_eq_le`: for any `0 ≤ p < q ≤ 18` with `(p, q) ≠ (0, 18)` and fixed `d : ℤ × ℤ`,
     peels 4 blocks (`B_out` or `B_in`) + 1 fixed coordinate to bound the constrained sum by
     `12^9 * C₄₅ * (n² (1 + ln n))^{17} / n² * (n / E_lo)`;
   - `sum_U18_subsum_band1_le`: sums over all `d ∈ openBox (18 * n)` with `rInfVec (primVec d) ≤ R0`;
   - `card_linePts_band1_hit_le`: for any line through `v` in primitive direction `e` with
     `R0 < rInfVec e` and any point `q`, at most `(2 R0 + 1)² + 1` points `w` on the line satisfy
     `rInfVec (primVec (w - q)) ≤ R0` (simultaneously covering midpoint-spine and midpoint-midpoint
     non-injectivity and Band-1 exclusions!).
2. **Part 2 — Exact `N = 40 * n` Periodic Extension `periodize40`**:
   - Embeds `[-19, 19]²` faithfully into `[-19/40, 19/40]² ⊂ (-1/2, 1/2)²` via `cut40` + `wrapSym`,
     producing a `1`-periodic `(40 * L + 80)`-Lipschitz function matching `F (v / n)` identically
     at all spine vertices `|v| ≤ 19 * n` so `tent2DTrigPoly_approx` applies directly at frequency
     `N = 40 * n` with ZERO boundary artifacts and ZERO wrap-around!
3. **Part 3 — Exact 5-Exclusion + Smoothing Gap on `P₁₈`** (Section 3E).
4. **Part 4 — Exact `N = 40 * n` Torus Expansion & Master Export `exists_D0_path_arith_smooth_P18`** (Section 4).
-/

namespace NoThreeInLine.Analytic

open scoped BigOperators
open Classical
open NoThreeInLine NoThreeInLine.Geometry

/-! ### Part 1: `(C4)` Subsum Equality, Band-1 Subsums & Line-Band-1 Intersection Cap -/

/-- Local copy of 1-coordinate peeling on `Fintype.piFinset (fun _ : {a // a ∈ A} => openBox n)`. -/
private lemma sum_pi_peel_one_coord_le' {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n) (E_lo : ℝ)
    (A : Finset α) {a₀ : α} (ha₀ : a₀ ∈ A)
    (g : ({a : α // a ∈ A.erase a₀} → ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ f_oth : {a : α // a ∈ A.erase a₀} → ℤ × ℤ, ∑ v ∈ openBox n, g f_oth v ≤ G) :
    ∑ f ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A} => openBox n),
      g (fun a => f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) (f ⟨a₀, ha₀⟩) *
        ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) ≤
      (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (A.card - 1) * G := by
  let e : ({a : α // a ∈ A} → ℤ × ℤ) ≃ ({a : α // a ∈ A.erase a₀} → ℤ × ℤ) × (ℤ × ℤ) :=
    { toFun := fun f => (fun a => f ⟨a.1, Finset.mem_of_mem_erase a.2⟩, f ⟨a₀, ha₀⟩)
      invFun := fun p a => if h : a.1 = a₀ then p.2 else p.1 ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩
      left_inv := fun f => by
        funext ⟨a, ha⟩; dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨p1, p2⟩ => by
        dsimp only
        exact Prod.ext (funext fun ⟨a, ha⟩ => by simp [(Finset.mem_erase.mp ha).1]) (by simp) }
  have hBij : ∑ f ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A} => openBox n),
      g (fun a => f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) (f ⟨a₀, ha₀⟩) *
        ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) =
      ∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
        (∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a)) * (∑ v ∈ openBox n, g f_oth v) := by
    have h1 : ∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
        (∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a)) * (∑ v ∈ openBox n, g f_oth v) =
        ∑ p ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n) ×ˢ openBox n,
          g p.1 p.2 * ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (p.1 a) := by
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun f_oth _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => mul_comm _ _
    rw [h1]
    refine Finset.sum_bij (fun f _ => e f) ?_ (fun _ _ _ _ h => e.injective h) ?_ (fun _ _ => rfl)
    · intro f hf; rw [Fintype.mem_piFinset] at hf
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun a => hf _, hf _⟩
    · intro p hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩; rw [Fintype.mem_piFinset] at h1
      refine ⟨e.symm p, Fintype.mem_piFinset.mpr fun a => ?_, e.apply_symm_apply p⟩
      dsimp [e]; split_ifs; exact h2; exact h1 _
  rw [hBij]
  have hSumProd : ∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
      ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a) =
      (∑ v ∈ openBox n, K0 n E_lo v) ^ (A.card - 1) := by
    rw [← Finset.prod_univ_sum, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem ha₀]
  have hSumK0Le := sum_K0_openBox_le hn E_lo
  have hSumK0NN : 0 ≤ ∑ v ∈ openBox n, K0 n E_lo v := Finset.sum_nonneg fun _ _ => K0_nonneg _ _ _
  calc _ ≤ ∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
            (∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a)) * G :=
          Finset.sum_le_sum fun f_oth _ => mul_le_mul_of_nonneg_left (hG f_oth) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
    _ = (∑ f_oth ∈ Fintype.piFinset (fun _ : {a : α // a ∈ A.erase a₀} => openBox n),
          ∏ a : {a : α // a ∈ A.erase a₀}, K0 n E_lo (f_oth a)) * G := (Finset.sum_mul _ _ _).symm
    _ = (∑ v ∈ openBox n, K0 n E_lo v) ^ (A.card - 1) * G := by rw [hSumProd]
    _ ≤ (12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ (A.card - 1) * G :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hSumK0NN hSumK0Le _) hG0

/-- **(C4) Fixed Subsum Constraint Bound on `U18 n w`**:
    For ANY `0 ≤ p < q ≤ 18` with `(p, q) ≠ (0, 18)` and ANY fixed `d : ℤ × ℤ`,
    constraining `∑_{i ∈ [p, q)} u_i = d` saves a factor `n * E_lo * (1 + ln n)`! -/
lemma sum_U18_subsum_eq_le {n : ℕ} (hn : 1 ≤ n) {E_lo : ℝ} (hElo : 1 ≤ E_lo)
    (w d : ℤ × ℤ) {p q : ℕ} (hpq : p < q) (hq18 : q ≤ 18) (hNotAll : ¬ (p = 0 ∧ q = 18))
    {C₄₅ : ℝ} (hC45 : 0 ≤ C₄₅)
    (hB4 : ∀ z : ℤ × ℤ, realConvK0 n E_lo 4 z ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2)) :
    let Intv : Finset (Fin 18) := Finset.univ.filter fun i : Fin 18 => p ≤ i.1 ∧ i.1 < q
    ∑ u ∈ U18 n w,
      (if (∑ i ∈ Intv, (u i).1) = d.1 ∧ (∑ i ∈ Intv, (u i).2) = d.2 then
        ∏ j : Fin 18, K0 n E_lo (u j) else 0) ≤
      (12 : ℝ) ^ 9 * C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * ((n : ℝ) / E_lo) := by
  intro Intv
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEloPos : 0 < E_lo := by linarith
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hG0 : 0 ≤ (n : ℝ) / E_lo := by positivity
  -- Partition `Fin 9` into blocks strictly inside `[p, q)` (`B_in`), strictly outside (`B_out`), and at most 2 cut blocks!
  set B_in : Finset (Fin 9) := Finset.univ.filter fun m : Fin 9 => p ≤ 2 * m.1 ∧ 2 * m.1 + 1 < q
  set B_out : Finset (Fin 9) := Finset.univ.filter fun m : Fin 9 => 2 * m.1 + 1 < p ∨ q ≤ 2 * m.1
  have hDisj : Disjoint B_in B_out := Finset.disjoint_filter.mpr fun m _ h1 h2 => by omega
  have hCutCard : (Finset.univ \ (B_in ∪ B_out)).card ≤ 2 := by
    let sCut : Finset (Fin 9) :=
      (if h1 : p / 2 < 9 then ({⟨p / 2, h1⟩} : Finset (Fin 9)) else ∅) ∪
      (if h2 : (p - 1) / 2 < 9 then ({⟨(p - 1) / 2, h2⟩} : Finset (Fin 9)) else ∅) ∪
      (if h3 : (q - 1) / 2 < 9 then ({⟨(q - 1) / 2, h3⟩} : Finset (Fin 9)) else ∅)
    -- Directly: every cut block satisfies `2 * m + 1 = p` (so `m = (p - 1) / 2`) OR `2 * m = q - 1` (so `m = (q - 1) / 2`)!
    let c1 : Fin 9 := ⟨(p - 1) / 2, by omega⟩
    let c2 : Fin 9 := ⟨(q - 1) / 2, by omega⟩
    have hSub : Finset.univ \ (B_in ∪ B_out) ⊆ {c1, c2} := fun m hm => by
      have hNot := (Finset.mem_sdiff.mp hm).2
      have hNotIn : ¬ (p ≤ 2 * m.1 ∧ 2 * m.1 + 1 < q) := fun h =>
        hNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hNotOut : ¬ (2 * m.1 + 1 < p ∨ q ≤ 2 * m.1) := fun h =>
        hNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hmP : 2 * m.1 < p
      · left; exact Fin.ext (by dsimp [c1]; omega)
      · right; exact Fin.ext (by dsimp [c2]; omega)
    exact le_trans (Finset.card_le_card hSub) (Finset.card_le_two)
  have hSumCards : 7 ≤ B_in.card + B_out.card := by
    have hU := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (B_in ∪ B_out))
    rw [Finset.card_union_of_disjoint hDisj, Finset.card_univ, Fintype.card_fin] at hU
    omega
  -- Unified helper: given `S ⊆ Fin 9` (`S.card = 4`), `A ⊆ Fin 18` disjoint from `I_S`, `a₀ ∈ A`, and target `t : ℤ × ℤ`,
  -- `∑_{u ∈ U18 n w, ∑_{i ∈ A} u_i = t} ∏ K0 ≤ 12^9 * C₄₅ * B^{17} / n² * (n / E_lo)`!
  have hPeelTarget : ∀ (S : Finset (Fin 9)), S.card = 4 →
      let I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
      ∀ (A : Finset (Fin 18)) (a₀ : Fin 18), Disjoint A I_S → a₀ ∈ A → ∀ t : ℤ × ℤ,
        ∑ u ∈ U18 n w,
          (if (∑ i ∈ A, (u i).1) = t.1 ∧ (∑ i ∈ A, (u i).2) = t.2 then
            ∏ j : Fin 18, K0 n E_lo (u j) else 0) ≤
        (12 : ℝ) ^ 9 * C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * ((n : ℝ) / E_lo) := by
    intro S hSCard I_S A a₀ hDisjA ha₀A t
    set Out : Finset (Fin 18) := Finset.univ.filter fun j => j ∉ I_S
    have hISCard : I_S.card = 8 := by
      have hBij : I_S.card = (S ×ˢ (Finset.univ : Finset Bool)).card := by
        refine Finset.card_bij (fun j _ => (⟨j.1 / 2, by omega⟩, decide (j.1 % 2 = 1))) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hj).2, Finset.mem_univ _⟩
        · intro j₁ _ j₂ _ hEq
          have h1 : j₁.1 / 2 = j₂.1 / 2 := congrArg (fun x => x.1.1) hEq
          have h2 : decide (j₁.1 % 2 = 1) = decide (j₂.1 % 2 = 1) := congrArg Prod.snd hEq
          have hMod : j₁.1 % 2 = j₂.1 % 2 := by
            by_cases hm1 : j₁.1 % 2 = 1
            · rw [decide_eq_true hm1] at h2; have := of_decide_eq_true h2.symm; omega
            · rw [decide_eq_false hm1] at h2; have := of_decide_eq_false h2.symm; omega
          exact Fin.ext (by omega)
        · intro ⟨m, b⟩ hmb
          have hmS : m ∈ S := (Finset.mem_product.mp hmb).1
          cases b
          · refine ⟨⟨2 * m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hD : (⟨(2 * m.1) / 2, by omega⟩ : Fin 9) = m := Fin.ext (by dsimp only; omega)
              rwa [hD]
            · exact Prod.ext (Fin.ext (by dsimp only; omega)) (by simp [show (2 * m.1) % 2 ≠ 1 by omega])
          · refine ⟨⟨2 * m.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hD : (⟨(2 * m.1 + 1) / 2, by omega⟩ : Fin 9) = m := Fin.ext (by dsimp only; omega)
              rwa [hD]
            · exact Prod.ext (Fin.ext (by dsimp only; omega)) (by simp [show (2 * m.1 + 1) % 2 = 1 by omega])
      rw [hBij, Finset.card_product, hSCard, Finset.card_univ, Fintype.card_bool]
    have hOutCard : Out.card = 10 := by
      have hAdd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 18))) (p := (· ∈ I_S))
      have hF : Finset.univ.filter (· ∈ I_S) = I_S := by ext j; simp
      rw [hF, hISCard, Finset.card_univ, Fintype.card_fin] at hAdd
      dsimp [Out]; omega
    have hASubOut : ∀ i ∈ A, i ∉ I_S := fun i hi => Finset.disjoint_left.mp hDisjA hi
    have ha₀Not : a₀ ∉ I_S := hASubOut a₀ ha₀A
    have ha₀Out : a₀ ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀Not⟩
    let extZ : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) → Fin 18 → ℤ × ℤ :=
      fun f i => if hi : i ∉ I_S then f ⟨i, hi⟩ else (0, 0)
    let H : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) → ℝ := fun f =>
      if (∑ i ∈ A, (extZ f i).1) = t.1 ∧ (∑ i ∈ A, (extZ f i).2) = t.2 then
        ∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (f j) else 0
    have hEqTerm : ∀ u : Fin 18 → ℤ × ℤ,
        (if (∑ i ∈ A, (u i).1) = t.1 ∧ (∑ i ∈ A, (u i).2) = t.2 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) =
        H (fun j => u j.1) * ∏ j ∈ I_S, K0 n E_lo (u j) := fun u => by
      have hS1 : ∑ i ∈ A, (extZ (fun j => u j.1) i).1 = ∑ i ∈ A, (u i).1 :=
        Finset.sum_congr rfl fun i hi => by simp [extZ, hASubOut i hi]
      have hS2 : ∑ i ∈ A, (extZ (fun j => u j.1) i).2 = ∑ i ∈ A, (u i).2 :=
        Finset.sum_congr rfl fun i hi => by simp [extZ, hASubOut i hi]
      have hProdSplit : ∏ j : Fin 18, K0 n E_lo (u j) =
          (∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (u j.1)) * ∏ j ∈ I_S, K0 n E_lo (u j) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin 18)) (· ∉ I_S)]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩) (fun _ _ => rfl)
        · exact congrArg (fun s => ∏ j ∈ s, K0 n E_lo (u j)) (by ext j; simp)
      dsimp only [H]; rw [hS1, hS2]
      split_ifs <;> [rw [hProdSplit]; rw [zero_mul]]
    simp_rw [hEqTerm]
    have hPeel := sum_U18_peel_blocks_le n E_lo w S (by rw [hSCard]; exact hB4) H
      (fun f => by dsimp only [H]; split_ifs; exact Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _; exact le_rfl)
    dsimp only at hPeel
    let extOth : ({a : Fin 18 // a ∈ Out.erase a₀} → ℤ × ℤ) → Fin 18 → ℤ × ℤ :=
      fun f_oth i => if hi : i ∈ Out.erase a₀ then f_oth ⟨i, hi⟩ else (0, 0)
    let g_in : ({a : Fin 18 // a ∈ Out.erase a₀} → ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun f_oth v_a0 =>
      if v_a0.1 = t.1 - ∑ i ∈ A.erase a₀, (extOth f_oth i).1 ∧
         v_a0.2 = t.2 - ∑ i ∈ A.erase a₀, (extOth f_oth i).2 then
        K0 n E_lo v_a0 else 0
    have hOutSumEq : ∑ f ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), H f =
        ∑ f ∈ Fintype.piFinset (fun _ : {a : Fin 18 // a ∈ Out} => openBox n),
          g_in (fun a => f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) (f ⟨a₀, ha₀Out⟩) *
            ∏ a : {a : Fin 18 // a ∈ Out.erase a₀}, K0 n E_lo (f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) := by
      let eSub : ({j : Fin 18 // j ∉ I_S} → ℤ × ℤ) ≃ ({a : Fin 18 // a ∈ Out} → ℤ × ℤ) :=
        { toFun := fun f a => f ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
          invFun := fun f j => f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Finset.sum_bij (fun f _ => eSub f) ?_ (fun _ _ _ _ h => eSub.injective h) ?_ ?_
      · intro f hf; rw [Fintype.mem_piFinset] at hf ⊢; intro a; exact hf _
      · intro f hf; rw [Fintype.mem_piFinset] at hf
        exact ⟨eSub.symm f, Fintype.mem_piFinset.mpr fun j => hf _, rfl⟩
      · intro f _
        have hS1 : ∑ i ∈ A, (extZ f i).1 =
            (f ⟨a₀, ha₀Not⟩).1 + ∑ i ∈ A.erase a₀, (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).1 := by
          rw [← Finset.add_sum_erase A (fun i => (extZ f i).1) ha₀A]
          refine congrArg₂ (· + ·) (by simp [extZ, ha₀Not]) (Finset.sum_congr rfl fun i hi => ?_)
          have hiNe : i ≠ a₀ := (Finset.mem_erase.mp hi).1
          have hiNot : i ∉ I_S := hASubOut i (Finset.mem_of_mem_erase hi)
          have hiOut : i ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNot⟩
          simp [extZ, extOth, eSub, hiNot, hiNe, hiOut]
        have hS2 : ∑ i ∈ A, (extZ f i).2 =
            (f ⟨a₀, ha₀Not⟩).2 + ∑ i ∈ A.erase a₀, (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).2 := by
          rw [← Finset.add_sum_erase A (fun i => (extZ f i).2) ha₀A]
          refine congrArg₂ (· + ·) (by simp [extZ, ha₀Not]) (Finset.sum_congr rfl fun i hi => ?_)
          have hiNe : i ≠ a₀ := (Finset.mem_erase.mp hi).1
          have hiNot : i ∉ I_S := hASubOut i (Finset.mem_of_mem_erase hi)
          have hiOut : i ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNot⟩
          simp [extZ, extOth, eSub, hiNot, hiNe, hiOut]
        have hProdA : ∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (f j) =
            K0 n E_lo (f ⟨a₀, ha₀Not⟩) *
            ∏ a : {a : Fin 18 // a ∈ Out.erase a₀}, K0 n E_lo (eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) := by
          have hL : ∏ j : {j : Fin 18 // j ∉ I_S}, K0 n E_lo (f j) = ∏ j ∈ Out, K0 n E_lo (extZ f j) :=
            Finset.prod_bij (fun j _ => j.1)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun j _ => by simp [extZ, j.2])
          have hR : ∏ a : {a : Fin 18 // a ∈ Out.erase a₀}, K0 n E_lo (eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) =
              ∏ j ∈ Out.erase a₀, K0 n E_lo (extZ f j) :=
            Finset.prod_bij (fun a _ => a.1) (fun a _ => a.2) (fun _ _ _ _ h => Subtype.ext h)
              (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
              (fun a _ => by simp [extZ, eSub, (Finset.mem_filter.mp (Finset.mem_of_mem_erase a.2)).2])
          rw [hL, hR, ← Finset.mul_prod_erase Out (fun j => K0 n E_lo (extZ f j)) ha₀Out]
          simp [extZ, ha₀Not]
        have hE0 : eSub f ⟨a₀, ha₀Out⟩ = f ⟨a₀, ha₀Not⟩ := rfl
        dsimp only [H, g_in]
        rw [hS1, hS2, hE0]
        have hIff : ((f ⟨a₀, ha₀Not⟩).1 + ∑ i ∈ A.erase a₀, (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).1 = t.1 ∧
            (f ⟨a₀, ha₀Not⟩).2 + ∑ i ∈ A.erase a₀, (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).2 = t.2) ↔
            ((f ⟨a₀, ha₀Not⟩).1 = t.1 - ∑ i ∈ A.erase a₀, (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).1 ∧
             (f ⟨a₀, ha₀Not⟩).2 = t.2 - ∑ i ∈ A.erase a₀, (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).2) := by
          omega
        by_cases hc : (f ⟨a₀, ha₀Not⟩).1 = t.1 - ∑ i ∈ A.erase a₀, (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).1 ∧
            (f ⟨a₀, ha₀Not⟩).2 = t.2 - ∑ i ∈ A.erase a₀, (extOth (fun a => eSub f ⟨a.1, Finset.mem_of_mem_erase a.2⟩) i).2
        · rw [if_pos (hIff.mpr hc), if_pos hc, hProdA]
        · rw [if_neg (mt hIff.mp hc), if_neg hc, zero_mul]
    have hGinBound : ∀ f_oth : {a : Fin 18 // a ∈ Out.erase a₀} → ℤ × ℤ, ∑ v ∈ openBox n, g_in f_oth v ≤ (n : ℝ) / E_lo := fun f_oth => by
      set v₀ : ℤ × ℤ := (t.1 - ∑ i ∈ A.erase a₀, (extOth f_oth i).1, t.2 - ∑ i ∈ A.erase a₀, (extOth f_oth i).2)
      by_cases hv₀ : v₀ ∈ openBox n
      · rw [Finset.sum_eq_single v₀]
        · dsimp [g_in, v₀]; rw [if_pos ⟨rfl, rfl⟩]; exact K0_le_div_Elo n hEloPos v₀
        · intro v _ hvNe; dsimp [g_in, v₀]; exact if_neg fun ⟨h1, h2⟩ => hvNe (Prod.ext h1 h2)
        · intro h; exact absurd hv₀ h
      · have hZero : ∑ v ∈ openBox n, g_in f_oth v = 0 := Finset.sum_eq_zero fun v hv => by
          dsimp [g_in, v₀]
          exact if_neg fun ⟨h1, h2⟩ => hv₀ ((show v₀ = v from Prod.ext h1.symm h2.symm) ▸ hv)
        rw [hZero]; exact hG0
    have hPeelCoord := sum_pi_peel_one_coord_le' hn E_lo Out ha₀Out g_in hG0 hGinBound
    rw [hOutCard] at hPeelCoord
    have hPowEq : C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2) *
        ((12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 9 * ((n : ℝ) / E_lo)) =
        (12 : ℝ) ^ 9 * C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * ((n : ℝ) / E_lo) := by ring
    calc _ ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2) *
              ∑ f ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), H f := hPeel
      _ ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2) *
              ((12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 9 * ((n : ℝ) / E_lo)) :=
            mul_le_mul_of_nonneg_left (by rw [hOutSumEq]; exact hPeelCoord) (by positivity)
      _ = _ := hPowEq
  -- Dispatch `4 ≤ B_out.card` vs `4 ≤ B_in.card`:
  by_cases hOut4 : 4 ≤ B_out.card
  · obtain ⟨S, hSSub, hSCard⟩ := Finset.exists_subset_card_eq hOut4
    let I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
    have hDisjIntv : Disjoint Intv I_S := Finset.disjoint_filter.mpr fun j _ h1 h2 => by
      have hB := (Finset.mem_filter.mp (hSSub h2)).2
      dsimp only at hB; omega
    have hpMem : (⟨p, by omega⟩ : Fin 18) ∈ Intv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    exact hPeelTarget S hSCard Intv ⟨p, by omega⟩ hDisjIntv hpMem d
  · have hIn4 : 4 ≤ B_in.card := by omega
    obtain ⟨S, hSSub, hSCard⟩ := Finset.exists_subset_card_eq hIn4
    let I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
    let Compl : Finset (Fin 18) := Finset.univ.filter fun i : Fin 18 => ¬ (p ≤ i.1 ∧ i.1 < q)
    have hDisjCompl : Disjoint Compl I_S := Finset.disjoint_filter.mpr fun j _ h1 h2 => by
      have hB := (Finset.mem_filter.mp (hSSub h2)).2
      dsimp only at hB; omega
    let a₀ : Fin 18 := if 0 < p then ⟨0, by omega⟩ else ⟨17, by omega⟩
    have ha₀Compl : a₀ ∈ Compl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp [a₀]; split_ifs <;> omega⟩
    -- On `u ∈ U18 n w`, `∑_{Intv} u = d ↔ ∑_{Compl} u = w - d`!
    have hEqSum : ∑ u ∈ U18 n w,
        (if (∑ i ∈ Intv, (u i).1) = d.1 ∧ (∑ i ∈ Intv, (u i).2) = d.2 then
          ∏ j : Fin 18, K0 n E_lo (u j) else 0) =
        ∑ u ∈ U18 n w,
          (if (∑ i ∈ Compl, (u i).1) = w.1 - d.1 ∧ (∑ i ∈ Compl, (u i).2) = w.2 - d.2 then
            ∏ j : Fin 18, K0 n E_lo (u j) else 0) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hU := (Finset.mem_filter.mp hu).2
      have hSp1 : (∑ i ∈ Intv, (u i).1) + (∑ i ∈ Compl, (u i).1) = w.1 := by
        rw [Finset.sum_filter_add_sum_filter_not]; exact hU.2.1
      have hSp2 : (∑ i ∈ Intv, (u i).2) + (∑ i ∈ Compl, (u i).2) = w.2 := by
        rw [Finset.sum_filter_add_sum_filter_not]; exact hU.2.2
      have hIff : ((∑ i ∈ Intv, (u i).1) = d.1 ∧ (∑ i ∈ Intv, (u i).2) = d.2) ↔
          ((∑ i ∈ Compl, (u i).1) = w.1 - d.1 ∧ (∑ i ∈ Compl, (u i).2) = w.2 - d.2) := by omega
      by_cases hc : (∑ i ∈ Intv, (u i).1) = d.1 ∧ (∑ i ∈ Intv, (u i).2) = d.2
      · rw [if_pos hc, if_pos (hIff.mp hc)]
      · rw [if_neg hc, if_neg (mt hIff.mpr hc)]
    rw [hEqSum]
    exact hPeelTarget S hSCard Compl a₀ hDisjCompl ha₀Compl (w.1 - d.1, w.2 - d.2)

/-- **(C4) Band-1 Subsum Sum Corollary on `U18 n w`**:
    Sums `sum_U18_subsum_eq_le` over ALL `d ∈ openBox (18 * n)` with `rInfVec (primVec d) ≤ R0`
    (which includes BOTH `d = (0, 0)` non-injectivity AND all Band-1 displacements `≤ R0`!). -/
lemma sum_U18_subsum_band1_le {n : ℕ} (hn : 1 ≤ n) {E_lo : ℝ} (hElo : 1 ≤ E_lo)
    (R0 : ℕ) (w : ℤ × ℤ) {p q : ℕ} (hpq : p < q) (hq18 : q ≤ 18) (hNotAll : ¬ (p = 0 ∧ q = 18))
    {C₄₅ : ℝ} (hC45 : 0 ≤ C₄₅)
    (hB4 : ∀ z : ℤ × ℤ, realConvK0 n E_lo 4 z ≤ C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2)) :
    let Intv : Finset (Fin 18) := Finset.univ.filter fun i : Fin 18 => p ≤ i.1 ∧ i.1 < q
    ∑ u ∈ U18 n w,
      (if rInfVec (primVec (∑ i ∈ Intv, (u i).1, ∑ i ∈ Intv, (u i).2)) ≤ R0 then
        ∏ j : Fin 18, K0 n E_lo (u j) else 0) ≤
      19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 * C₄₅ *
        ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / E_lo := by
  intro Intv
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEloPos : 0 < E_lo := by linarith
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  set D_b1 : Finset (ℤ × ℤ) := (openBox (18 * n)).filter fun d => rInfVec (primVec d) ≤ R0
  -- Cardinality bound `D_b1.card ≤ 18 * (2 R0 + 1)^2 * n + 1 ≤ 19 * (2 R0 + 1)^2 * n`:
  have hCardD : D_b1.card ≤ 19 * (2 * R0 + 1) ^ 2 * n := by
    have hSplit : D_b1 ⊆ insert ((0 : ℤ), (0 : ℤ)) (D_b1.erase (0, 0)) := fun d hd => by
      by_cases h0 : d = (0, 0); exact Finset.mem_insert.mpr (Or.inl h0)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h0, hd⟩))
    have hNzCard : (D_b1.erase (0, 0)).card ≤ (2 * R0 + 1) ^ 2 * (18 * n) := by
      have hInj : (D_b1.erase (0, 0)).card ≤ (intBox R0 ×ˢ Finset.Icc 1 (18 * n)).card := by
        refine Finset.card_le_card_of_injOn (fun d => (primVec d, gcdVec d)) ?_ ?_
        · intro d hd
          have hdNe : d ≠ (0, 0) := (Finset.mem_erase.mp hd).1
          have hdIn := Finset.mem_filter.mp (Finset.mem_erase.mp hd).2
          have hdBox := mem_openBox_iff.mp hdIn.1
          have hrLe : rInfVec (primVec d) ≤ R0 := hdIn.2
          have hgPos : 1 ≤ gcdVec d := gcdVec_pos_of_ne_zero hdNe
          have hRInfEq : rInfVec d = gcdVec d * rInfVec (primVec d) := by
            have h := mul_primVec_eq d
            have h1 : d.1 = (gcdVec d : ℤ) * (primVec d).1 := (congrArg Prod.fst h).symm
            have h2 : d.2 = (gcdVec d : ℤ) * (primVec d).2 := (congrArg Prod.snd h).symm
            unfold rInfVec
            rw [h1, h2, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_max_mul_left]
          have hPrimPos : 1 ≤ rInfVec (primVec d) := by
            by_contra h0
            have h1 : (primVec d).1.natAbs = 0 := by unfold rInfVec at h0; omega
            have h2 : (primVec d).2.natAbs = 0 := by unfold rInfVec at h0; omega
            have hP0 : primVec d = (0, 0) := Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2)
            have hM := mul_primVec_eq d; rw [hP0] at hM; simp at hM; exact hdNe hM.symm
          have hRInfLt : rInfVec d < 18 * n := max_lt hdBox.1 hdBox.2
          have hgLe : gcdVec d ≤ 18 * n := by
            have : gcdVec d ≤ gcdVec d * rInfVec (primVec d) := Nat.le_mul_of_pos_right _ hPrimPos
            omega
          refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩,
            Finset.mem_Icc.mpr ⟨hgPos, hgLe⟩⟩
          · have h1 : (primVec d).1.natAbs ≤ R0 := le_trans (le_max_left _ _) hrLe
            dsimp only; constructor <;> omega
          · have h2 : (primVec d).2.natAbs ≤ R0 := le_trans (le_max_right _ _) hrLe
            dsimp only; constructor <;> omega
        · intro d₁ _ d₂ _ hEq
          have hP : primVec d₁ = primVec d₂ := congrArg Prod.fst hEq
          have hG : gcdVec d₁ = gcdVec d₂ := congrArg Prod.snd hEq
          rw [← mul_primVec_eq d₁, ← mul_primVec_eq d₂, hP, hG]
      have hBoxCard : (intBox R0).card = (2 * R0 + 1) ^ 2 := by
        unfold intBox; rw [Finset.card_product, Int.card_Icc]
        have h1 : ((R0 : ℤ) + 1 - -(R0 : ℤ)).toNat = 2 * R0 + 1 := by omega
        rw [h1, sq]
      rw [Finset.card_product, hBoxCard, Nat.card_Icc, Nat.add_sub_cancel] at hInj
      exact hInj
    have h1 : D_b1.card ≤ 1 + (D_b1.erase (0, 0)).card := by
      have := le_trans (Finset.card_le_card hSplit) (Finset.card_insert_le _ _)
      omega
    have hPos1 : 1 ≤ (2 * R0 + 1) ^ 2 * n := Nat.mul_pos (by positivity) hn
    nlinarith
  -- Every `u ∈ U18 n w` has `∑_{Intv} u ∈ openBox (18 * n)`:
  have hSubInBox : ∀ u ∈ U18 n w, (∑ i ∈ Intv, (u i).1, ∑ i ∈ Intv, (u i).2) ∈ openBox (18 * n) := fun u hu => by
    have huPi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
    have hAbsSum : ∀ (f : Fin 18 → ℤ), (∀ i, (f i).natAbs < n) → (∑ i ∈ Intv, f i).natAbs < 18 * n := fun f hf => by
      have h1 : (∑ i ∈ Intv, f i).natAbs ≤ ∑ i ∈ Intv, (f i).natAbs := by
        induction Intv using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
      have h2 : ∑ i ∈ Intv, (f i).natAbs ≤ ∑ _i ∈ Intv, (n - 1) :=
        Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hf i)
      rw [Finset.sum_const, smul_eq_mul] at h2
      have hC : Intv.card ≤ 18 := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      have hMul : Intv.card * (n - 1) ≤ 18 * (n - 1) := Nat.mul_le_mul_right _ hC
      omega
    exact mem_openBox_iff.mpr ⟨hAbsSum (fun i => (u i).1) (fun i => (mem_openBox_iff.mp (huPi i)).1),
      hAbsSum (fun i => (u i).2) (fun i => (mem_openBox_iff.mp (huPi i)).2)⟩
  -- Rewrite indicator as sum over `d ∈ D_b1` and swap sums:
  have hRewrite : ∑ u ∈ U18 n w,
      (if rInfVec (primVec (∑ i ∈ Intv, (u i).1, ∑ i ∈ Intv, (u i).2)) ≤ R0 then
        ∏ j : Fin 18, K0 n E_lo (u j) else 0) =
      ∑ d ∈ D_b1, ∑ u ∈ U18 n w,
        (if (∑ i ∈ Intv, (u i).1) = d.1 ∧ (∑ i ∈ Intv, (u i).2) = d.2 then
          ∏ j : Fin 18, K0 n E_lo (u j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    set d₀ : ℤ × ℤ := (∑ i ∈ Intv, (u i).1, ∑ i ∈ Intv, (u i).2)
    by_cases hR : rInfVec (primVec d₀) ≤ R0
    · rw [if_pos hR]
      have hd₀Mem : d₀ ∈ D_b1 := Finset.mem_filter.mpr ⟨hSubInBox u hu, hR⟩
      rw [Finset.sum_eq_single d₀]
      · exact (if_pos ⟨rfl, rfl⟩).symm
      · intro d _ hdNe; exact if_neg fun ⟨h1, h2⟩ => hdNe (Prod.ext h1.symm h2.symm)
      · intro h; exact absurd hd₀Mem h
    · rw [if_neg hR]; symm
      refine Finset.sum_eq_zero fun d hd => if_neg fun ⟨h1, h2⟩ => hR ?_
      have hEq : d₀ = d := Prod.ext h1 h2
      rw [hEq]; exact (Finset.mem_filter.mp hd).2
  rw [hRewrite]
  calc ∑ d ∈ D_b1, ∑ u ∈ U18 n w,
        (if (∑ i ∈ Intv, (u i).1) = d.1 ∧ (∑ i ∈ Intv, (u i).2) = d.2 then
          ∏ j : Fin 18, K0 n E_lo (u j) else 0)
      ≤ ∑ _d ∈ D_b1, ((12 : ℝ) ^ 9 * C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * ((n : ℝ) / E_lo)) :=
        Finset.sum_le_sum fun d _ => sum_U18_subsum_eq_le hn hElo w d hpq hq18 hNotAll hC45 hB4
    _ = (D_b1.card : ℝ) * ((12 : ℝ) ^ 9 * C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * ((n : ℝ) / E_lo)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((19 * (2 * R0 + 1) ^ 2 * n : ℕ) : ℝ) *
          ((12 : ℝ) ^ 9 * C₄₅ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / ((n : ℝ) ^ 2) * ((n : ℝ) / E_lo)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCardD) (by positivity)
    _ = 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 * C₄₅ *
          ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 17 / E_lo := by
        push_cast; field_simp [hnPos.ne', hEloPos.ne']

/-- **Line vs. Point Band-1 / Non-Injectivity Hit Cap (`card_linePts_band1_hit_le`)**:
    For ANY line through `v` with primitive direction `e` satisfying `R0 < rInfVec e`, and ANY point
    `q : Fin n × Fin n`, at most `(2 R0 + 1)² + 1` points `w` on the line satisfy
    `rInfVec (primVec (w - q)) ≤ R0` (covering BOTH `w = q` and all Band-1 directions `≤ R0`)! -/
lemma card_linePts_band1_hit_le {n R0 : ℕ} (v q : Fin n × Fin n) {e : ℤ × ℤ}
    (hePrim : IsPrimitiveVec e) (hR0 : R0 < rInfVec e)
    (S : Finset (Fin n × Fin n))
    (hLine : ∀ w ∈ S, det2 e ((w.1.1 : ℤ) - (v.1.1 : ℤ), (w.2.1 : ℤ) - (v.2.1 : ℤ)) = 0) :
    (S.filter fun w => rInfVec (primVec ((w.1.1 : ℤ) - (q.1.1 : ℤ), (w.2.1 : ℤ) - (q.2.1 : ℤ))) ≤ R0).card ≤
      (2 * R0 + 1) ^ 2 + 1 := by
  set F := S.filter fun w => rInfVec (primVec ((w.1.1 : ℤ) - (q.1.1 : ℤ), (w.2.1 : ℤ) - (q.2.1 : ℤ))) ≤ R0
  have hSub : F ⊆ insert q (F.erase q) := fun w hw => by
    by_cases hEq : w = q; exact Finset.mem_insert.mpr (Or.inl hEq)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hEq, hw⟩))
  have hEraseCard : (F.erase q).card ≤ (2 * R0 + 1) ^ 2 := by
    have hInj : (F.erase q).card ≤ (intBox R0).card := by
      refine Finset.card_le_card_of_injOn
        (fun w => primVec ((w.1.1 : ℤ) - (q.1.1 : ℤ), (w.2.1 : ℤ) - (q.2.1 : ℤ))) ?_ ?_
      · intro w hw
        have hrLe : rInfVec (primVec ((w.1.1 : ℤ) - (q.1.1 : ℤ), (w.2.1 : ℤ) - (q.2.1 : ℤ))) ≤ R0 :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩
        · have h1 := le_trans (le_max_left _ _) hrLe; dsimp only; constructor <;> omega
        · have h2 := le_trans (le_max_right _ _) hrLe; dsimp only; constructor <;> omega
      · intro w₁ hw₁ w₂ hw₂ hEqP
        by_contra hNe
        have hw₁S : w₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₁).2).1
        have hw₂S : w₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₂).2).1
        have hD1 := hLine w₁ hw₁S
        have hD2 := hLine w₂ hw₂S
        set d₁ : ℤ × ℤ := ((w₁.1.1 : ℤ) - (q.1.1 : ℤ), (w₁.2.1 : ℤ) - (q.2.1 : ℤ))
        set d₂ : ℤ × ℤ := ((w₂.1.1 : ℤ) - (q.1.1 : ℤ), (w₂.2.1 : ℤ) - (q.2.1 : ℤ))
        set e' : ℤ × ℤ := primVec d₁
        have hP2 : primVec d₂ = e' := hEqP.symm
        have hd₁Ne : d₁ ≠ (0, 0) := fun h0 => (Finset.mem_erase.mp hw₁).1
          (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; dsimp [d₁] at this; omega))
            (Fin.ext (by have := congrArg Prod.snd h0; dsimp [d₁] at this; omega)))
        have hDiffNe : ((w₁.1.1 : ℤ) - (w₂.1.1 : ℤ), (w₁.2.1 : ℤ) - (w₂.2.1 : ℤ)) ≠ (0, 0) := fun h0 => hNe
          (Prod.ext (Fin.ext (by have := congrArg Prod.fst h0; dsimp at this; omega))
            (Fin.ext (by have := congrArg Prod.snd h0; dsimp at this; omega)))
        -- `w₁ - w₂ = (g₁ - g₂) * e'`, while `det2 e (w₁ - w₂) = 0`, forcing `det2 e e' = 0`!
        have hm1 := mul_primVec_eq d₁
        have hm2 := mul_primVec_eq d₂; rw [hP2] at hm2
        set Δg : ℤ := (gcdVec d₁ : ℤ) - (gcdVec d₂ : ℤ)
        have hDiff1 : (w₁.1.1 : ℤ) - (w₂.1.1 : ℤ) = Δg * e'.1 := by
          have a1 := congrArg Prod.fst hm1; have a2 := congrArg Prod.fst hm2
          dsimp [d₁, d₂, Δg, e'] at a1 a2 ⊢; linarith
        have hDiff2 : (w₁.2.1 : ℤ) - (w₂.2.1 : ℤ) = Δg * e'.2 := by
          have a1 := congrArg Prod.snd hm1; have a2 := congrArg Prod.snd hm2
          dsimp [d₁, d₂, Δg, e'] at a1 a2 ⊢; linarith
        have hΔgNe : Δg ≠ 0 := fun h0 => hDiffNe (Prod.ext (by rw [hDiff1, h0, zero_mul]) (by rw [hDiff2, h0, zero_mul]))
        have hDetDiff : det2 e ((w₁.1.1 : ℤ) - (w₂.1.1 : ℤ), (w₁.2.1 : ℤ) - (w₂.2.1 : ℤ)) = 0 := by
          unfold det2 at hD1 hD2 ⊢; dsimp only at hD1 hD2 ⊢; linarith
        have hDetEE' : det2 e e' = 0 := by
          have hMul : Δg * det2 e e' = 0 := by
            unfold det2 at hDetDiff ⊢; rw [hDiff1, hDiff2] at hDetDiff; linarith
          exact (mul_eq_zero.mp hMul).resolve_left hΔgNe
        -- Both `e` and `e'` are primitive and parallel, so `rInfVec e = rInfVec e' ≤ R0`, contradicting `R0 < rInfVec e`!
        have he'Prim : IsPrimitiveVec e' := isPrimitiveVec_primVec hd₁Ne
        have heNe0 : e ≠ (0, 0) := fun h0 => by
          have h1 : e.1.natAbs.gcd e.2.natAbs = 1 := hePrim
          rw [h0] at h1; norm_num at h1
        have he'Ne0 : e' ≠ (0, 0) := fun h0 => by
          have h1 : e'.1.natAbs.gcd e'.2.natAbs = 1 := he'Prim
          rw [h0] at h1; norm_num at h1
        have hSameR : rInfVec e = rInfVec e' := by
          have hPar := parallel_same_rInfPrim heNe0 he'Ne0 hDetEE'
          have hE : primVec e = e := by
            have hg1 : gcdVec e = 1 := hePrim
            have hm := mul_primVec_eq e; rw [hg1] at hm; simpa using hm
          have hE' : primVec e' = e' := by
            have hg1 : gcdVec e' = 1 := he'Prim
            have hm := mul_primVec_eq e'; rw [hg1] at hm; simpa using hm
          simpa [hE, hE'] using hPar
        have hrLe : rInfVec e' ≤ R0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hw₁).2).2
        omega
    have hBoxCard : (intBox R0).card = (2 * R0 + 1) ^ 2 := by
      unfold intBox; rw [Finset.card_product, Int.card_Icc]
      have h1 : ((R0 : ℤ) + 1 - -(R0 : ℤ)).toNat = 2 * R0 + 1 := by omega
      rw [h1, sq]
    rwa [hBoxCard] at hInj
  have := le_trans (Finset.card_le_card hSub) (Finset.card_insert_le _ _)
  omega

/-! ### Part 2: Exact `N = 40 * n` Periodic Extension `periodize40` -/

/-- `1`-periodic `40`-Lipschitz cutoff equal to `1` on `distToInt t ≤ 19/40` and `0` at `distToInt t = 1/2`. -/
noncomputable def cut40 (t : ℝ) : ℝ :=
  max 0 (min 1 (40 * (1 / 2 - distToInt t)))

/-- Symmetric representative `wrapSym t = t - ⌊t + 1/2⌋ ∈ [-1/2, 1/2)`. -/
noncomputable def wrapSym (t : ℝ) : ℝ :=
  t - (⌊t + 1 / 2⌋ : ℝ)

/-- Exact `1`-periodic extension of ANY function `F : ℝ × ℝ → ℝ` from `[-19, 19]²` to `𝕋² = (ℝ/ℤ)²`
    scaled by `1 / 40`, matching `F (v / n)` identically at `v / (40 * n)` for all `|v| ≤ 19 * n`! -/
noncomputable def periodize40 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  F (40 * wrapSym p.1, 40 * wrapSym p.2) * cut40 p.1 * cut40 p.2

lemma cut40_bounds (t : ℝ) : 0 ≤ cut40 t ∧ cut40 t ≤ 1 := by
  unfold cut40
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma cut40_eq_one_of_dist_le {t : ℝ} (ht : distToInt t ≤ 19 / 40) : cut40 t = 1 := by
  unfold cut40
  have h1 : 1 ≤ 40 * (1 / 2 - distToInt t) := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma cut40_le_mul (t : ℝ) : cut40 t ≤ 40 * (1 / 2 - distToInt t) := by
  unfold cut40
  have hNN : 0 ≤ 40 * (1 / 2 - distToInt t) := by linarith [distToInt_le_half t]
  exact max_le hNN (min_le_right _ _)

lemma abs_cut40_sub_le (x y : ℝ) : |cut40 x - cut40 y| ≤ 40 * distToInt (x - y) := by
  have hDist : |distToInt x - distToInt y| ≤ distToInt (x - y) := by
    have h1 : distToInt x ≤ distToInt y + distToInt (x - y) := by
      have := distToInt_add_le y (x - y); rwa [add_sub_cancel] at this
    have h2 : distToInt y ≤ distToInt x + distToInt (x - y) := by
      have := distToInt_add_le x (y - x)
      rw [add_sub_cancel, show y - x = -(x - y) by ring, distToInt_neg] at this
      exact this
    rw [abs_le]; constructor <;> linarith
  have hClamp : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b => by
    have hMin : |min 1 a - min 1 b| ≤ |a - b| := by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb, sub_self, abs_zero]
      · exact abs_nonneg _
      · rw [abs_of_nonneg (by linarith)]; linarith [le_abs_self (a - b)]
      · rw [abs_of_nonpos (by linarith)]; linarith [neg_le_abs (a - b)]
      · exact le_rfl
    rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb, sub_self, abs_zero, sub_zero, zero_sub, abs_neg]
    · exact hMin
    · rw [abs_le] at hMin; rw [abs_of_nonneg ha]; linarith
    · rw [abs_le] at hMin; rw [abs_of_nonneg hb]; linarith
    · exact abs_nonneg _
  unfold cut40
  calc _ ≤ |(40 * (1 / 2 - distToInt x)) - (40 * (1 / 2 - distToInt y))| := hClamp _ _
    _ = 40 * |distToInt x - distToInt y| := by
        rw [show 40 * (1 / 2 - distToInt x) - 40 * (1 / 2 - distToInt y) = (-40) * (distToInt x - distToInt y) by ring, abs_mul]
        norm_num
    _ ≤ 40 * distToInt (x - y) := mul_le_mul_of_nonneg_left hDist (by norm_num)

lemma wrapSym_bounds (t : ℝ) : -1 / 2 ≤ wrapSym t ∧ wrapSym t < 1 / 2 := by
  unfold wrapSym
  have h1 := Int.floor_le (t + 1 / 2)
  have h2 := Int.lt_floor_add_one (t + 1 / 2)
  constructor <;> linarith

lemma wrapSym_eq_self {t : ℝ} (h1 : -1 / 2 ≤ t) (h2 : t < 1 / 2) : wrapSym t = t := by
  unfold wrapSym
  have hFl : ⌊t + 1 / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hFl, Int.cast_zero, sub_zero]

lemma abs_wrapSym_eq_distToInt (t : ℝ) : |wrapSym t| = distToInt t := by
  have hB := wrapSym_bounds t
  have hPer : distToInt (wrapSym t) = distToInt t := by
    unfold wrapSym
    rw [sub_eq_add_neg, show -((⌊t + 1 / 2⌋ : ℤ) : ℝ) = ((-⌊t + 1 / 2⌋ : ℤ) : ℝ) by push_cast; ring]
    exact distToInt_add_int t (-⌊t + 1 / 2⌋)
  rw [← hPer]
  rcases le_or_gt 0 (wrapSym t) with h0 | h0
  · rw [abs_of_nonneg h0, distToInt_eq_self_of_Icc h0 hB.2.le]
  · rw [abs_of_neg h0, ← distToInt_neg, distToInt_eq_self_of_Icc (by linarith) (by linarith)]

lemma wrapSym_sub_or_near_seam (x y : ℝ) :
    |wrapSym x - wrapSym y| ≤ distToInt (x - y) ∨
    (1 / 2 - distToInt (x - y) ≤ distToInt x ∧ 1 / 2 - distToInt (x - y) ≤ distToInt y) := by
  set sx := wrapSym x; set sy := wrapSym y
  have hBx := wrapSym_bounds x; have hBy := wrapSym_bounds y
  have hD : distToInt (sx - sy) = distToInt (x - y) := by
    have hEq : sx - sy = (x - y) + (((⌊y + 1 / 2⌋ - ⌊x + 1 / 2⌋ : ℤ) : ℝ)) := by
      dsimp [sx, sy, wrapSym]; push_cast; ring
    rw [hEq, distToInt_add_int]
  by_cases hHalf : |sx - sy| ≤ 1 / 2
  · left
    rw [← hD]
    rcases le_or_gt 0 (sx - sy) with h0 | h0
    · rw [abs_of_nonneg h0] at hHalf ⊢; rw [distToInt_eq_self_of_Icc h0 hHalf]
    · rw [abs_of_neg h0] at hHalf ⊢; rw [← distToInt_neg, distToInt_eq_self_of_Icc (by linarith) hHalf]
  · right
    push Not at hHalf
    have hLt1 : |sx - sy| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hD1 : distToInt (x - y) = 1 - |sx - sy| := by
      rw [← hD]
      rcases le_or_gt 0 (sx - sy) with h0 | h0
      · rw [abs_of_nonneg h0] at hHalf hLt1 ⊢; exact distToInt_eq_one_sub_of_Icc hHalf.le hLt1
      · rw [abs_of_neg h0] at hHalf hLt1 ⊢; rw [← distToInt_neg]; exact distToInt_eq_one_sub_of_Icc hHalf.le hLt1
    have hAbsX : |sx| = distToInt x := abs_wrapSym_eq_distToInt x
    have hAbsY : |sy| = distToInt y := abs_wrapSym_eq_distToInt y
    have hTri : |sx - sy| ≤ |sx| + |sy| := abs_sub sx sy
    have hXLe : |sx| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hYLe : |sy| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    constructor <;> linarith

/-- Exact agreement `periodize40 F (v / (40 n)) = F (v / n)` for EVERY `|v.1|, |v.2| ≤ 19 * n` (`n ≥ 1`)! -/
lemma periodize40_eq_of_box19 (F : ℝ × ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) {v : ℤ × ℤ}
    (hv1 : v.1.natAbs ≤ 19 * n) (hv2 : v.2.natAbs ≤ 19 * n) :
    periodize40 F ((v.1 : ℝ) / (40 * (n : ℝ)), (v.2 : ℝ) / (40 * (n : ℝ))) =
      F ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hCoord : ∀ z : ℤ, z.natAbs ≤ 19 * n →
      wrapSym ((z : ℝ) / (40 * (n : ℝ))) = (z : ℝ) / (40 * (n : ℝ)) ∧
      cut40 ((z : ℝ) / (40 * (n : ℝ))) = 1 := fun z hz => by
    have hAbsZ : |(z : ℝ)| ≤ 19 * (n : ℝ) := by
      have h1 : (z.natAbs : ℝ) ≤ 19 * (n : ℝ) := by exact_mod_cast hz
      have hEqAbs : |(z : ℝ)| = (z.natAbs : ℝ) := by
        rcases le_or_gt 0 z with h0 | h0
        · rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ (z : ℝ))]
          have hI : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := by rw [Int.natAbs_of_nonneg h0]
          simpa using hI.symm
        · rw [abs_of_neg (by exact_mod_cast h0 : (z : ℝ) < 0)]
          have hI : ((z.natAbs : ℤ) : ℝ) = -(z : ℝ) := by
            have := Int.ofNat_natAbs_of_nonpos h0.le; exact_mod_cast this
          simpa using hI.symm
      rw [hEqAbs]; exact h1
    have hAbsQ : |(z : ℝ) / (40 * (n : ℝ))| ≤ 19 / 40 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 40 * (n : ℝ)), div_le_iff₀ (by positivity)]
      linarith
    have hB := abs_le.mp hAbsQ
    have hW : wrapSym ((z : ℝ) / (40 * (n : ℝ))) = (z : ℝ) / (40 * (n : ℝ)) :=
      wrapSym_eq_self (by linarith) (by linarith)
    have hDist : distToInt ((z : ℝ) / (40 * (n : ℝ))) ≤ 19 / 40 := by
      rw [← abs_wrapSym_eq_distToInt, hW]; exact hAbsQ
    exact ⟨hW, cut40_eq_one_of_dist_le hDist⟩
  have h1 := hCoord v.1 hv1; have h2 := hCoord v.2 hv2
  unfold periodize40; rw [h1.1, h1.2, h2.1, h2.2, mul_one, mul_one]
  congr 1; exact Prod.ext (by field_simp [hnPos.ne']) (by field_simp [hnPos.ne'])

lemma abs_periodize40_le_one {F : ℝ × ℝ → ℝ} (hF : ∀ p, |F p| ≤ 1) (p : ℝ × ℝ) :
    |periodize40 F p| ≤ 1 := by
  unfold periodize40
  have c1 := cut40_bounds p.1; have c2 := cut40_bounds p.2
  rw [abs_mul, abs_mul, abs_of_nonneg c1.1, abs_of_nonneg c2.1]
  calc |F (40 * wrapSym p.1, 40 * wrapSym p.2)| * cut40 p.1 * cut40 p.2
      ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hF _) c1.2 c1.1 zero_le_one) c2.2 c2.1 (by norm_num)
    _ = 1 := by ring

/-- Exact `1`-periodic `distToInt`-Lipschitz bound on `periodize40 F` for ANY `L`-Lipschitz `|F| ≤ 1`! -/
lemma periodize40_lip_distToInt {F : ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hF1 : ∀ p, |F p| ≤ 1)
    (hLip : ∀ p q : ℝ × ℝ, |F p - F q| ≤ L * max |p.1 - q.1| |p.2 - q.2|)
    (x y x' y' : ℝ) :
    |periodize40 F (x, y) - periodize40 F (x', y')| ≤
      (40 * L + 80) * max (distToInt (x - x')) (distToInt (y - y')) := by
  set d := max (distToInt (x - x')) (distToInt (y - y'))
  have hd1 : distToInt (x - x') ≤ d := le_max_left _ _
  have hd2 : distToInt (y - y') ≤ d := le_max_right _ _
  have hdNN : 0 ≤ d := le_trans (distToInt_nonneg _) hd1
  rcases wrapSym_sub_or_near_seam x x' with hxW | ⟨hxS, hx'S⟩
  · rcases wrapSym_sub_or_near_seam y y' with hyW | ⟨hyS, hy'S⟩
    · -- Both coordinates away from seam: standard 3-term triangle inequality!
      have cx := cut40_bounds x; have cy := cut40_bounds y
      have cx' := cut40_bounds x'; have cy' := cut40_bounds y'
      have hFdiff : |F (40 * wrapSym x, 40 * wrapSym y) - F (40 * wrapSym x', 40 * wrapSym y')| ≤ 40 * L * d := by
        have hM1 : |40 * wrapSym x - 40 * wrapSym x'| ≤ 40 * d := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
          exact mul_le_mul_of_nonneg_left (le_trans hxW hd1) (by norm_num)
        have hM2 : |40 * wrapSym y - 40 * wrapSym y'| ≤ 40 * d := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
          exact mul_le_mul_of_nonneg_left (le_trans hyW hd2) (by norm_num)
        have hL0 := hLip (40 * wrapSym x, 40 * wrapSym y) (40 * wrapSym x', 40 * wrapSym y')
        dsimp only at hL0
        calc |F (40 * wrapSym x, 40 * wrapSym y) - F (40 * wrapSym x', 40 * wrapSym y')|
            ≤ L * max |40 * wrapSym x - 40 * wrapSym x'| |40 * wrapSym y - 40 * wrapSym y'| := hL0
          _ ≤ L * (40 * d) := mul_le_mul_of_nonneg_left (max_le hM1 hM2) hL
          _ = 40 * L * d := by ring
      set fx := F (40 * wrapSym x, 40 * wrapSym y)
      set fx' := F (40 * wrapSym x', 40 * wrapSym y')
      have hDecomp : fx * cut40 x * cut40 y - fx' * cut40 x' * cut40 y' =
          (fx - fx') * (cut40 x * cut40 y) + fx' * ((cut40 x - cut40 x') * cut40 y) +
          fx' * (cut40 x' * (cut40 y - cut40 y')) := by ring
      unfold periodize40; dsimp only; rw [hDecomp]
      have t1 : |(fx - fx') * (cut40 x * cut40 y)| ≤ 40 * L * d := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg cx.1 cy.1)]
        calc |fx - fx'| * (cut40 x * cut40 y) ≤ |fx - fx'| * 1 :=
              mul_le_mul_of_nonneg_left (mul_le_one₀ cx.2 cy.1 cy.2) (abs_nonneg _)
          _ ≤ 40 * L * d := by linarith
      have t2 : |fx' * ((cut40 x - cut40 x') * cut40 y)| ≤ 40 * d := by
        rw [abs_mul, abs_mul, abs_of_nonneg cy.1]
        have h2a : |cut40 x - cut40 x'| * cut40 y ≤ 40 * distToInt (x - x') * 1 :=
          mul_le_mul (abs_cut40_sub_le x x') cy.2 cy.1 (by linarith [distToInt_nonneg (x - x')])
        calc |fx'| * (|cut40 x - cut40 x'| * cut40 y) ≤ 1 * (40 * distToInt (x - x') * 1) :=
              mul_le_mul (hF1 _) h2a (mul_nonneg (abs_nonneg _) cy.1) zero_le_one
          _ ≤ 40 * d := by linarith
      have t3 : |fx' * (cut40 x' * (cut40 y - cut40 y'))| ≤ 40 * d := by
        rw [abs_mul, abs_mul, abs_of_nonneg cx'.1]
        have h3a : cut40 x' * |cut40 y - cut40 y'| ≤ 1 * (40 * distToInt (y - y')) :=
          mul_le_mul cx'.2 (abs_cut40_sub_le y y') (abs_nonneg _) zero_le_one
        calc |fx'| * (cut40 x' * |cut40 y - cut40 y'|) ≤ 1 * (1 * (40 * distToInt (y - y'))) :=
              mul_le_mul (hF1 _) h3a (mul_nonneg cx'.1 (abs_nonneg _)) zero_le_one
          _ ≤ 40 * d := by linarith
      have hA1 := abs_add_le ((fx - fx') * (cut40 x * cut40 y) + fx' * ((cut40 x - cut40 x') * cut40 y))
        (fx' * (cut40 x' * (cut40 y - cut40 y')))
      have hA2 := abs_add_le ((fx - fx') * (cut40 x * cut40 y)) (fx' * ((cut40 x - cut40 x') * cut40 y))
      linarith
    · -- `y, y'` straddle seam: BOTH `cut40 y ≤ 40 d` and `cut40 y' ≤ 40 d`!
      have hy1 : cut40 y ≤ 40 * d := le_trans (cut40_le_mul y) (by linarith)
      have hy2 : cut40 y' ≤ 40 * d := le_trans (cut40_le_mul y') (by linarith)
      have hP1 : |periodize40 F (x, y)| ≤ 40 * d := by
        unfold periodize40; dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg (cut40_bounds x).1, abs_of_nonneg (cut40_bounds y).1]
        calc |F (40 * wrapSym x, 40 * wrapSym y)| * cut40 x * cut40 y
            ≤ 1 * 1 * (40 * d) := mul_le_mul (mul_le_mul (hF1 _) (cut40_bounds x).2 (cut40_bounds x).1 zero_le_one) hy1 (cut40_bounds y).1 (by norm_num)
          _ = 40 * d := by ring
      have hP2 : |periodize40 F (x', y')| ≤ 40 * d := by
        unfold periodize40; dsimp only
        rw [abs_mul, abs_mul, abs_of_nonneg (cut40_bounds x').1, abs_of_nonneg (cut40_bounds y').1]
        calc |F (40 * wrapSym x', 40 * wrapSym y')| * cut40 x' * cut40 y'
            ≤ 1 * 1 * (40 * d) := mul_le_mul (mul_le_mul (hF1 _) (cut40_bounds x').2 (cut40_bounds x').1 zero_le_one) hy2 (cut40_bounds y').1 (by norm_num)
          _ = 40 * d := by ring
      have hT := abs_sub (periodize40 F (x, y)) (periodize40 F (x', y'))
      nlinarith
  · -- `x, x'` straddle seam: BOTH `cut40 x ≤ 40 d` and `cut40 x' ≤ 40 d`!
    have hx1 : cut40 x ≤ 40 * d := le_trans (cut40_le_mul x) (by linarith)
    have hx2 : cut40 x' ≤ 40 * d := le_trans (cut40_le_mul x') (by linarith)
    have hP1 : |periodize40 F (x, y)| ≤ 40 * d := by
      unfold periodize40; dsimp only
      rw [abs_mul, abs_mul, abs_of_nonneg (cut40_bounds x).1, abs_of_nonneg (cut40_bounds y).1]
      calc |F (40 * wrapSym x, 40 * wrapSym y)| * cut40 x * cut40 y
          ≤ 1 * (40 * d) * 1 := mul_le_mul (mul_le_mul (hF1 _) hx1 (cut40_bounds x).1 zero_le_one) (cut40_bounds y).2 (cut40_bounds y).1 (by positivity)
        _ = 40 * d := by ring
    have hP2 : |periodize40 F (x', y')| ≤ 40 * d := by
      unfold periodize40; dsimp only
      rw [abs_mul, abs_mul, abs_of_nonneg (cut40_bounds x').1, abs_of_nonneg (cut40_bounds y').1]
      calc |F (40 * wrapSym x', 40 * wrapSym y')| * cut40 x' * cut40 y'
          ≤ 1 * (40 * d) * 1 := mul_le_mul (mul_le_mul (hF1 _) hx2 (cut40_bounds x').1 zero_le_one) (cut40_bounds y').2 (cut40_bounds y').1 (by positivity)
        _ = 40 * d := by ring
    have hT := abs_sub (periodize40 F (x, y)) (periodize40 F (x', y'))
    nlinarith

/-! ### Part 3: Section 3E — Exact 5-Exclusion + Smoothing Gap on `P₁₈` -/

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

private lemma scInd_bounds' (P : Prop) [Decidable P] : 0 ≤ scInd P ∧ scInd P ≤ 1 := by
  unfold scInd; split_ifs <;> norm_num

private lemma openBox_card_le_four_sq {n : ℕ} (hn : 1 ≤ n) :
    ((openBox n).card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
  have hSub2 : openBox n ⊆ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) := fun v hv => by
    have hB := mem_openBox_iff.mp hv
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hC2 : (openBox n).card ≤ (2 * n - 1) ^ 2 := by
    have h1 := Finset.card_le_card hSub2; rw [Finset.card_product, Int.card_Icc] at h1
    have h2 : (((n - 1 : ℕ) : ℤ) + 1 - -((n - 1 : ℕ) : ℤ)).toNat = 2 * n - 1 := by omega
    rwa [h2, ← sq] at h1
  have hLe4 : (openBox n).card ≤ 4 * n ^ 2 := le_trans hC2 <| by
    calc (2 * n - 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
      _ = 4 * n ^ 2 := by ring
  exact_mod_cast hLe4

/-- Real finite product telescope bound: if `|a i|, |b i| ≤ C i` (`0 ≤ C i`), then
    `|∏ a - ∏ b| ≤ ∑ j, |a j - b j| * ∏_{i ≠ j} C i`. -/
lemma abs_prod_sub_prod_le_real {m : ℕ} (a b C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (ha : ∀ i, |a i| ≤ C i) (hb : ∀ i, |b i| ≤ C i) :
    |∏ i : Fin m, a i - ∏ i : Fin m, b i| ≤
      ∑ j : Fin m, |a j - b j| * ∏ i ∈ Finset.univ.erase j, C i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    set Pa := ∏ i : Fin k, a i.castSucc
    set Pb := ∏ i : Fin k, b i.castSucc
    have hDecomp : Pa * a (Fin.last k) - Pb * b (Fin.last k) =
        (Pa - Pb) * a (Fin.last k) + Pb * (a (Fin.last k) - b (Fin.last k)) := by ring
    rw [hDecomp]
    have hIH := ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => C i.castSucc)
      (fun i => hC _) (fun i => ha _) (fun i => hb _)
    have hPb : |Pb| ≤ ∏ i : Fin k, C i.castSucc := by
      dsimp [Pb]; rw [Finset.abs_prod]
      exact prod_le_prod_nonneg _ (fun _ _ => abs_nonneg _) (fun i _ => hb i.castSucc)
    have hLastErase : ∏ i ∈ (Finset.univ : Finset (Fin (k + 1))).erase (Fin.last k), C i =
        ∏ i : Fin k, C i.castSucc := by
      refine Finset.prod_bij (fun i hi => ⟨i.1, by
          have hNe : i ≠ Fin.last k := (Finset.mem_erase.mp hi).1
          have hV : i.1 ≠ k := fun h => hNe (Fin.ext h)
          have := i.2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨j.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hCastErase : ∀ j : Fin k,
        (∏ i ∈ (Finset.univ : Finset (Fin k)).erase j, C i.castSucc) * C (Fin.last k) =
        ∏ i ∈ (Finset.univ : Finset (Fin (k + 1))).erase j.castSucc, C i := fun j => by
      have hMemL : Fin.last k ∈ (Finset.univ : Finset (Fin (k + 1))).erase j.castSucc :=
        Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ C hMemL, mul_comm]
      congr 1
      refine Finset.prod_bij (fun i _ => i.castSucc)
        (fun i hi => Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (Fin.castSucc_injective _ h), Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h => Fin.castSucc_injective _ h)
        (fun i hi => by
          have h1 := Finset.mem_erase.mp hi
          have h2 := Finset.mem_erase.mp h1.2
          have hiLt : i.1 < k := by have := i.2; have : i.1 ≠ k := fun h => h1.1 (Fin.ext h); omega
          refine ⟨⟨i.1, hiLt⟩, Finset.mem_erase.mpr ⟨fun h => h2.1 (Fin.ext (by simpa using congrArg Fin.val h)), Finset.mem_univ _⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    calc |(Pa - Pb) * a (Fin.last k) + Pb * (a (Fin.last k) - b (Fin.last k))|
        ≤ |(Pa - Pb) * a (Fin.last k)| + |Pb * (a (Fin.last k) - b (Fin.last k))| := abs_add_le _ _
      _ = |Pa - Pb| * |a (Fin.last k)| + |Pb| * |a (Fin.last k) - b (Fin.last k)| := by rw [abs_mul, abs_mul]
      _ ≤ (∑ j : Fin k, |a j.castSucc - b j.castSucc| * ∏ i ∈ (Finset.univ : Finset (Fin k)).erase j, C i.castSucc) * C (Fin.last k) +
          (∏ i : Fin k, C i.castSucc) * |a (Fin.last k) - b (Fin.last k)| :=
            add_le_add (mul_le_mul hIH (ha _) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => hC _)))
              (mul_le_mul_of_nonneg_right hPb (abs_nonneg _))
      _ = (∑ j : Fin k, |a j.castSucc - b j.castSucc| * ∏ i ∈ (Finset.univ : Finset (Fin (k + 1))).erase j.castSucc, C i) +
          |a (Fin.last k) - b (Fin.last k)| * ∏ i ∈ (Finset.univ : Finset (Fin (k + 1))).erase (Fin.last k), C i := by
            rw [Finset.sum_mul, hLastErase, mul_comm (∏ i : Fin k, C i.castSucc)]
            congr 1; refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc, hCastErase j]

/-- Complex finite product telescope bound for uniformly bounded factors `‖a i‖, ‖b i‖ ≤ M`, `‖a i - b i‖ ≤ δ`. -/
lemma norm_prod_sub_prod_le_complex {m : ℕ} (hm : 1 ≤ m) (a b : Fin m → ℂ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (ha : ∀ i, ‖a i‖ ≤ M) (hb : ∀ i, ‖b i‖ ≤ M) (hd : ∀ i, ‖a i - b i‖ ≤ δ) :
    ‖∏ i : Fin m, a i - ∏ i : Fin m, b i‖ ≤ (m : ℝ) * M ^ (m - 1) * δ := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Fin.prod_univ_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
    exact hd 0
  | succ k hk ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    set Pa := ∏ i : Fin k, a i.castSucc
    set Pb := ∏ i : Fin k, b i.castSucc
    have hDecomp : Pa * a (Fin.last k) - Pb * b (Fin.last k) =
        (Pa - Pb) * a (Fin.last k) + Pb * (a (Fin.last k) - b (Fin.last k)) := by ring
    rw [hDecomp]
    have hIH := ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => ha _) (fun i => hb _) (fun i => hd _)
    have hPb : ‖Pb‖ ≤ M ^ k := by
      dsimp [Pb]; rw [norm_prod]
      calc ∏ i : Fin k, ‖b i.castSucc‖ ≤ ∏ _i : Fin k, M :=
            prod_le_prod_nonneg _ (fun _ _ => norm_nonneg _) (fun i _ => hb _)
        _ = M ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hPowEq : M ^ (k - 1) * M = M ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    calc ‖(Pa - Pb) * a (Fin.last k) + Pb * (a (Fin.last k) - b (Fin.last k))‖
        ≤ ‖(Pa - Pb) * a (Fin.last k)‖ + ‖Pb * (a (Fin.last k) - b (Fin.last k))‖ := norm_add_le _ _
      _ = ‖Pa - Pb‖ * ‖a (Fin.last k)‖ + ‖Pb‖ * ‖a (Fin.last k) - b (Fin.last k)‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((k : ℝ) * M ^ (k - 1) * δ) * M + M ^ k * δ :=
            add_le_add (mul_le_mul hIH (ha _) (norm_nonneg _) (by positivity))
              (mul_le_mul hPb (hd _) (norm_nonneg _) (by positivity))
      _ = (k : ℝ) * (M ^ (k - 1) * M) * δ + M ^ k * δ := by ring
      _ = ((k + 1 : ℕ) : ℝ) * M ^ ((k + 1) - 1) * δ := by rw [hPowEq, Nat.add_sub_cancel]; push_cast; ring

/-- Full 9-block unmodulated sum over `U18 n w` bounded by `realConvK0 n E_lo 9`! -/
lemma sum_U18_K0_le (n : ℕ) (E_lo : ℝ) (w : ℤ × ℤ) {B₉ : ℝ}
    (hB9 : ∀ z : ℤ × ℤ, realConvK0 n E_lo 9 z ≤ B₉) :
    ∑ u ∈ U18 n w, ∏ j : Fin 18, K0 n E_lo (u j) ≤ B₉ := by
  let S : Finset (Fin 9) := Finset.univ
  have hSCard : S.card = 9 := by decide
  let I_S : Finset (Fin 18) := Finset.univ.filter fun j => (⟨j.1 / 2, by omega⟩ : Fin 9) ∈ S
  have hISUniv : I_S = Finset.univ := by ext j; simp [I_S, S]
  have hPeel := sum_U18_peel_blocks_le n E_lo w S (by rwa [hSCard]) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  dsimp only at hPeel
  have hEmpty : IsEmpty {j : Fin 18 // j ∉ I_S} := ⟨fun ⟨j, hj⟩ => hj (hISUniv ▸ Finset.mem_univ j)⟩
  have hCardPi : (Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n)).card = 1 := by
    rw [Fintype.card_piFinset]; exact Finset.prod_eq_one fun ⟨j, hj⟩ _ => absurd (hISUniv ▸ Finset.mem_univ j) hj
  have hSumOne : ∑ _u_out ∈ Fintype.piFinset (fun _ : {j : Fin 18 // j ∉ I_S} => openBox n), (1 : ℝ) = 1 := by
    rw [Finset.sum_const, hCardPi, one_smul]
  have hLhs : ∑ u ∈ U18 n w, ∏ j : Fin 18, K0 n E_lo (u j) =
      ∑ u ∈ U18 n w, (1 : ℝ) * ∏ j ∈ I_S, K0 n E_lo (u j) :=
    Finset.sum_congr rfl fun u _ => by rw [one_mul, hISUniv]
  rw [hLhs]; rw [hSumOne, mul_one] at hPeel; exact hPeel

/-- Line midpoint count at integer vertex `v : ℤ × ℤ` (zero outside `[0, n)²`). -/
noncomputable def lineCardAt {n : ℕ} (hn : 1 ≤ n) (v : ℤ × ℤ) (e : ℤ × ℤ) (P : StripPoly) : ℝ :=
  if h : 0 ≤ v.1 ∧ v.1 < (n : ℤ) ∧ 0 ≤ v.2 ∧ v.2 < (n : ℤ) then
    ((scLinePtsDir (⟨v.1.toNat, by omega⟩, ⟨v.2.toNat, by omega⟩) e (scLatticeCellPts n P.toSet)).card : ℝ)
  else 0

/-- Raw discrete spine-midpoint product sum on `U18 n (z - x)`. -/
noncomputable def p18Raw {n : ℕ} (hn : 1 ≤ n) (E_lo : ℝ)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly) (x z : Fin n × Fin n) : ℝ :=
  let w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
  ∑ u ∈ U18 n w,
    if ∀ j : Fin 18, E_lo < (rInfVec (primVec (u j)) : ℝ) ∧ u j ≠ (0, 0) then
      (∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
                             ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet)) *
      (∏ j : Fin 18, lineCardAt hn (spinePos18 x u j.1) (primVec (u j)) (P_m j))
    else 0

/-- Continuous chord-length sum on `U18 n (z - x)`. -/
noncomputable def p18Chord {n : ℕ} (E_lo : ℝ)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly) (x z : Fin n × Fin n) : ℝ :=
  let w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
  ∑ u ∈ U18 n w,
    (∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
                           ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet)) *
    (∏ j : Fin 18, K0 n E_lo (u j) *
      chordLen (P_m j).toSet (((spinePos18 x u j.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.1).2 : ℝ) / (n : ℝ)) (primVec (u j)))

/-- Combined internal step factor `F_{j₀}(e, p) = 1_{¬bad(P_m(j₀+1), e)} * polyBumpPlus(P_v j₀, η, p) * chordLen(P_m(j₀+1), p, e)`. -/
noncomputable def p18StepFun (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly)
    (ε_bad η : ℝ) (j₀ : Fin 17) (e : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad e then 0
  else polyBumpPlus (P_v j₀) η p * chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet p e

/-- Good-angle smoothed-bump sum on `U18 n (z - x)`. -/
noncomputable def p18GoodPlus {n : ℕ} (E_lo ε_bad η : ℝ)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly) (x z : Fin n × Fin n) : ℝ :=
  let w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
  ∑ u ∈ U18 n w,
    (K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))) *
    ∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
      p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))
        (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))

/-- Degree-`K` 2D trigonometric polynomial evaluator of `tent2DTrigCoeff M F`. -/
noncomputable def tent2DTrigEval (M K : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ∑ k₁ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ k₂ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    tent2DTrigCoeff M F k₁ k₂ *
      Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (p.1 : ℂ) + (k₂ : ℂ) * (p.2 : ℂ)))

/-- Fully smoothed complex trigonometric-polynomial proxy `p18Sm` at torus period `N = 40 * n`. -/
noncomputable def p18Sm {n : ℕ} (E_lo ε_bad η : ℝ) (M K : ℕ)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly) (x z : Fin n × Fin n) : ℂ :=
  let w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
  ∑ u ∈ U18 n w,
    ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ) *
    ∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ) *
      tent2DTrigEval M K (periodize40 (p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))))
        (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (40 * (n : ℝ)), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (40 * (n : ℝ)))

lemma p18StepFun_bounds (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly)
    {ε_bad η : ℝ} (hη : 0 < η) (j₀ : Fin 17) (e : ℤ × ℤ) (p : ℝ × ℝ) :
    0 ≤ p18StepFun P_v P_m ε_bad η j₀ e p ∧ p18StepFun P_v P_m ε_bad η j₀ e p ≤ 1 := by
  unfold p18StepFun; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · have hB := polyBump_sandwich (P_v j₀) hη p
    have hB0 : 0 ≤ polyBumpPlus (P_v j₀) η p := le_trans hB.1 (le_trans hB.2.1 hB.2.2.1)
    have hB1 : polyBumpPlus (P_v j₀) η p ≤ 1 := hB.2.2.2
    have hC0 := chordLen_nonneg (P_m ⟨j₀.1 + 1, by omega⟩).toSet p e
    have hC1 := chordLen_le_one (P_m ⟨j₀.1 + 1, by omega⟩).measurableSet p e
    exact ⟨mul_nonneg hB0 hC0, by nlinarith⟩

lemma p18StepFun_lip (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly)
    {ε_bad η : ℝ} (hε : 0 < ε_bad) (hη : 0 < η) (j₀ : Fin 17) (e : ℤ × ℤ) (p q : ℝ × ℝ) :
    |p18StepFun P_v P_m ε_bad η j₀ e p - p18StepFun P_v P_m ε_bad η j₀ e q| ≤
      (2 * (P_v j₀).normalSum / η + 4 / ε_bad) * max |p.1 - q.1| |p.2 - q.2| := by
  unfold p18StepFun; split_ifs with hBad
  · rw [sub_self, abs_zero]
    have hNS := (P_v j₀).normalSum_pos
    exact mul_nonneg (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))
  · have hB_p := polyBump_sandwich (P_v j₀) hη p
    have hBp0 : 0 ≤ polyBumpPlus (P_v j₀) η p := le_trans hB_p.1 (le_trans hB_p.2.1 hB_p.2.2.1)
    have hBp1 : polyBumpPlus (P_v j₀) η p ≤ 1 := hB_p.2.2.2
    have hCq0 := chordLen_nonneg (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e
    have hCq1 := chordLen_le_one (P_m ⟨j₀.1 + 1, by omega⟩).measurableSet q e
    have hDecomp : polyBumpPlus (P_v j₀) η p * chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet p e -
        polyBumpPlus (P_v j₀) η q * chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e =
        polyBumpPlus (P_v j₀) η p * (chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet p e - chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e) +
        (polyBumpPlus (P_v j₀) η p - polyBumpPlus (P_v j₀) η q) * chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e := by ring
    rw [hDecomp]
    have h1 : |polyBumpPlus (P_v j₀) η p * (chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet p e - chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e)| ≤
        (4 / ε_bad) * max |p.1 - q.1| |p.2 - q.2| := by
      rw [abs_mul, abs_of_nonneg hBp0]
      have hCh := abs_chordLen_sub_le_of_goodAngle (P_m ⟨j₀.1 + 1, by omega⟩) hε hBad p q
      calc polyBumpPlus (P_v j₀) η p * |chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet p e - chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e|
          ≤ 1 * ((4 / ε_bad) * max |p.1 - q.1| |p.2 - q.2|) := mul_le_mul hBp1 hCh (abs_nonneg _) zero_le_one
        _ = (4 / ε_bad) * max |p.1 - q.1| |p.2 - q.2| := one_mul _
    have h2 : |(polyBumpPlus (P_v j₀) η p - polyBumpPlus (P_v j₀) η q) * chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e| ≤
        (2 * (P_v j₀).normalSum / η) * max |p.1 - q.1| |p.2 - q.2| := by
      rw [abs_mul, abs_of_nonneg hCq0]
      have hLipB := polyBumpPlus_lipschitz (P_v j₀) hη p q
      calc |polyBumpPlus (P_v j₀) η p - polyBumpPlus (P_v j₀) η q| * chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e
          ≤ ((2 * (P_v j₀).normalSum / η) * max |p.1 - q.1| |p.2 - q.2|) * 1 :=
            mul_le_mul hLipB hCq1 hCq0 (mul_nonneg (by have := (P_v j₀).normalSum_pos; positivity) (le_trans (abs_nonneg _) (le_max_left _ _)))
        _ = (2 * (P_v j₀).normalSum / η) * max |p.1 - q.1| |p.2 - q.2| := mul_one _
    have hTri := abs_add_le
      (polyBumpPlus (P_v j₀) η p * (chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet p e - chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e))
      ((polyBumpPlus (P_v j₀) η p - polyBumpPlus (P_v j₀) η q) * chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet q e)
    linarith

/-- Helper: every spine vertex `spinePos18 x u m` for `u ∈ U18 n w` lies in `[-19 n, 19 n]²`. -/
lemma spinePos18_natAbs_le {n : ℕ} (hn : 1 ≤ n) (x : Fin n × Fin n) {w : ℤ × ℤ} {u : Fin 18 → ℤ × ℤ}
    (hu : u ∈ U18 n w) (m : ℕ) :
    (spinePos18 x u m).1.natAbs ≤ 19 * n ∧ (spinePos18 x u m).2.natAbs ≤ 19 * n := by
  have huPi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
  have hOne : ∀ (a : Fin n) (f : Fin 18 → ℤ), (∀ i, (f i).natAbs < n) →
      ((a.1 : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 < m), f i).natAbs ≤ 19 * n := fun a f hf => by
    set S := Finset.univ.filter (fun i : Fin 18 => i.1 < m)
    have hSum : (∑ i ∈ S, f i).natAbs ≤ ∑ i ∈ S, (f i).natAbs := by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons b s hb ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    have hLe : ∑ i ∈ S, (f i).natAbs ≤ ∑ _i ∈ S, n := Finset.sum_le_sum fun i _ => (hf i).le
    rw [Finset.sum_const, smul_eq_mul] at hLe
    have hC : S.card ≤ 18 := le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
    have h1 := Int.natAbs_add_le (a.1 : ℤ) (∑ i ∈ S, f i)
    have ha : ((a.1 : ℤ)).natAbs < n := by simpa using a.2
    have hMul : S.card * n ≤ 18 * n := Nat.mul_le_mul_right n hC
    omega
  unfold spinePos18
  exact ⟨hOne x.1 (fun i => (u i).1) (fun i => (mem_openBox_iff.mp (huPi i)).1),
         hOne x.2 (fun i => (u i).2) (fun i => (mem_openBox_iff.mp (huPi i)).2)⟩

/-- Helper: `spinePos18 x u 0 = x` and on `u ∈ U18 n (z - x)`, `spinePos18 x u 18 = z`. -/
lemma spinePos18_zero_and_18 {n : ℕ} (x z : Fin n × Fin n) {u : Fin 18 → ℤ × ℤ}
    (hu : u ∈ U18 n ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))) :
    spinePos18 x u 0 = ((x.1.1 : ℤ), (x.2.1 : ℤ)) ∧
    spinePos18 x u 18 = ((z.1.1 : ℤ), (z.2.1 : ℤ)) := by
  have hU := (Finset.mem_filter.mp hu).2
  constructor
  · unfold spinePos18
    have hE : Finset.univ.filter (fun i : Fin 18 => i.1 < 0) = ∅ := by ext i; simp
    rw [hE, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
  · unfold spinePos18
    have hF : Finset.univ.filter (fun i : Fin 18 => i.1 < 18) = Finset.univ := by ext i; simp
    rw [hF, hU.2.1, hU.2.2]
    exact Prod.ext (by ring) (by ring)

/-- Helper: difference of two spine vertices `spinePos18 x u q - spinePos18 x u p` equals `∑_{p ≤ i < q} u i`. -/
lemma spinePos18_sub_eq_sum {n : ℕ} (x : Fin n × Fin n) (u : Fin 18 → ℤ × ℤ) {p q : ℕ} (hpq : p ≤ q) :
    ((spinePos18 x u q).1 - (spinePos18 x u p).1, (spinePos18 x u q).2 - (spinePos18 x u p).2) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p ≤ i.1 ∧ i.1 < q), (u i).1,
       ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p ≤ i.1 ∧ i.1 < q), (u i).2) := by
  have hUnion : Finset.univ.filter (fun i : Fin 18 => i.1 < q) =
      Finset.univ.filter (fun i : Fin 18 => i.1 < p) ∪
      Finset.univ.filter (fun i : Fin 18 => p ≤ i.1 ∧ i.1 < q) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hDisj : Disjoint (Finset.univ.filter (fun i : Fin 18 => i.1 < p))
      (Finset.univ.filter (fun i : Fin 18 => p ≤ i.1 ∧ i.1 < q)) :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
  unfold spinePos18; dsimp only
  rw [hUnion, Finset.sum_union hDisj, Finset.sum_union hDisj]
  exact Prod.ext (by ring) (by ring)

/-- Helper: `rInfVec (primVec (-d)) = rInfVec (primVec d)` for any `d : ℤ × ℤ`. -/
lemma rInfVec_primVec_neg (d : ℤ × ℤ) : rInfVec (primVec (-d.1, -d.2)) = rInfVec (primVec d) := by
  by_cases h0 : d = (0, 0)
  · rw [h0]; simp
  · have hNegNe : (-d.1, -d.2) ≠ (0, 0) := fun h => h0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
      (by have := congrArg Prod.snd h; dsimp at this; omega))
    have hDet : det2 (-d.1, -d.2) d = 0 := by unfold det2; dsimp only; ring
    exact parallel_same_rInfPrim hNegNe h0 hDet

private lemma card_piFinset_filter_coord {α : Type*} [DecidableEq α]
    (L : Fin 18 → Finset α) (k : Fin 18) (P : α → Prop) [DecidablePred P] :
    ((Fintype.piFinset L).filter fun m => P (m k)).card =
      ((L k).filter P).card * ∏ j ∈ (Finset.univ : Finset (Fin 18)).erase k, (L j).card := by
  have hProd : (((L k).filter P) ×ˢ Fintype.piFinset (fun j : {j : Fin 18 // j ≠ k} => L j.1)).card =
      ((L k).filter P).card * ∏ j ∈ (Finset.univ : Finset (Fin 18)).erase k, (L j).card := by
    rw [Finset.card_product, Fintype.card_piFinset]
    exact congrArg (((L k).filter P).card * ·)
      (Finset.prod_bij (fun j _ => j.1) (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl))
  rw [← hProd]
  refine Finset.card_bij (fun m _ => (m k, fun j : {j : Fin 18 // j ≠ k} => m j.1)) ?_ ?_ ?_
  · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmB, hmP⟩; have hmL := Fintype.mem_piFinset.mp hmB
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hmL k, hmP⟩, Fintype.mem_piFinset.mpr fun j => hmL j.1⟩
  · intro m₁ _ m₂ _ hEq
    funext j; by_cases hjk : j = k
    · subst hjk; exact congrArg Prod.fst hEq
    · exact congrFun (congrArg Prod.snd hEq) ⟨j, hjk⟩
  · intro ⟨w₀, f₀⟩ hwf
    rcases Finset.mem_product.mp hwf with ⟨hw₀, hf₀⟩
    rcases Finset.mem_filter.mp hw₀ with ⟨hwL, hwP⟩
    have hfL := Fintype.mem_piFinset.mp hf₀
    refine ⟨fun j => if h : j = k then w₀ else f₀ ⟨j, h⟩,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => by split_ifs with h; exact h ▸ hwL; exact hfL _,
        by simpa using hwP⟩,
      Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])⟩

private lemma card_piFinset_filter_pair_le {α : Type*} [DecidableEq α]
    (L : Fin 18 → Finset α) {k₁ k₂ : Fin 18} (hNe : k₁ ≠ k₂)
    (P : α → α → Prop) [DecidableRel P] {B : ℕ}
    (hB : ∀ q : α, ((L k₁).filter fun w => P w q).card ≤ B) :
    ((Fintype.piFinset L).filter fun m => P (m k₁) (m k₂)).card ≤
      B * ∏ j ∈ (Finset.univ : Finset (Fin 18)).erase k₁, (L j).card := by
  let Oth := Fintype.piFinset (fun j : {j : Fin 18 // j ≠ k₁} => L j.1)
  have hFib : ((Fintype.piFinset L).filter fun m => P (m k₁) (m k₂)).card ≤
      ∑ f_oth ∈ Oth, ((L k₁).filter fun w => P w (f_oth ⟨k₂, hNe.symm⟩)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun m => ⟨fun j : {j : Fin 18 // j ≠ k₁} => m j.1, m k₁⟩) ?_ ?_
    · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmB, hmP⟩; have hmL := Fintype.mem_piFinset.mp hmB
      exact Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun j => hmL j.1, Finset.mem_filter.mpr ⟨hmL k₁, hmP⟩⟩
    · intro m₁ _ m₂ _ hEq
      have h1 : (fun j : {j : Fin 18 // j ≠ k₁} => m₁ j.1) = (fun j => m₂ j.1) := congrArg Sigma.fst hEq
      have h2 : m₁ k₁ = m₂ k₁ := eq_of_heq (Sigma.mk.inj hEq).2
      funext j; by_cases hjk : j = k₁
      · subst hjk; exact h2
      · exact congrFun h1 ⟨j, hjk⟩
  have hOthCard : Oth.card = ∏ j ∈ (Finset.univ : Finset (Fin 18)).erase k₁, (L j).card := by
    dsimp [Oth]; rw [Fintype.card_piFinset]
    exact Finset.prod_bij (fun j _ => j.1) (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  calc _ ≤ ∑ _f_oth ∈ Oth, B := le_trans hFib (Finset.sum_le_sum fun f_oth _ => hB _)
    _ = Oth.card * B := by rw [Finset.sum_const, smul_eq_mul]
    _ = B * ∏ j ∈ (Finset.univ : Finset (Fin 18)).erase k₁, (L j).card := by rw [hOthCard, mul_comm]

set_option maxHeartbeats 400000 in
/-- **Step 3E-1 (`p18Raw_sub_exact_bounds`)**:
    For `x ≠ z` and `(R0 : ℝ) < E_lo`, `stripPolyPathCount ≤ p18Raw` AND the exclusion remainder
    `p18Raw - stripPolyPathCount` is bounded by `R_collinear + R_spine_band1 + R_mid_bad`! -/
lemma p18Raw_sub_exact_bounds {n R0 : ℕ} (hn : 1 ≤ n) {E_lo : ℝ} (hElo : 1 ≤ E_lo)
    (hR0Lt : (R0 : ℝ) < E_lo)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly)
    {x z : Fin n × Fin n} (hxz : x ≠ z)
    {C_all : ℝ} (hCall : 0 ≤ C_all)
    (hB4 : ∀ z' : ℤ × ℤ, realConvK0 n E_lo 4 z' ≤ C_all * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2))
    (hB7 : ∀ z' : ℤ × ℤ, realConvK0 n E_lo 7 z' ≤ C_all * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 14 / ((n : ℝ) ^ 2))
    (hB8 : ∀ z' : ℤ × ℤ, realConvK0 n E_lo 8 z' ≤ C_all * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 16 / ((n : ℝ) ^ 2)) :
    let B : ℝ := (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))
    let T18 : ℝ := B ^ 18 / ((n : ℝ) ^ 2)
    0 ≤ p18Raw hn E_lo P_v P_m x z - stripPolyPathCount R0 E_lo P_v P_m x z ∧
    p18Raw hn E_lo P_v P_m x z - stripPolyPathCount R0 E_lo P_v P_m x z ≤
      C_all * T18 *
        ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2 +
         (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) +
         666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) := by
  intro B T18
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have h1LogPos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hEloPos : 0 < E_lo := by linarith
  set w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
  set G := Finset.univ.filter (IsStripPolyGeoPath (n := n) (r := 18) R0 E_lo P_v P_m x z)
  let stepOf : (Fin 37 → Fin n × Fin n) → (Fin 18 → ℤ × ℤ) := fun f j =>
    (((f ⟨2 * j.1 + 2, by omega⟩).1.1 : ℤ) - ((f ⟨2 * j.1, by omega⟩).1.1 : ℤ),
     ((f ⟨2 * j.1 + 2, by omega⟩).2.1 : ℤ) - ((f ⟨2 * j.1, by omega⟩).2.1 : ℤ))
  -- Spine reconstruction helper for any `f ∈ G`:
  have hFInU18 : ∀ f ∈ G, stepOf f ∈ U18 n w ∧
      (∀ j : Fin 18, E_lo < (rInfVec (primVec (stepOf f j)) : ℝ) ∧ stepOf f j ≠ (0, 0)) ∧
      (∀ p : Fin 19, spinePos18 x (stepOf f) p.1 = (((f ⟨2 * p.1, by omega⟩).1.1 : ℤ), ((f ⟨2 * p.1, by omega⟩).2.1 : ℤ))) := by
    intro f hf
    have hP := (Finset.mem_filter.mp hf).2
    have hSpine : ∀ k : ℕ, (hk : k ≤ 18) →
        spinePos18 x (stepOf f) k = (((f ⟨2 * k, by omega⟩).1.1 : ℤ), ((f ⟨2 * k, by omega⟩).2.1 : ℤ)) := fun k => by
      induction k with
      | zero =>
        intro _; unfold spinePos18
        have hE : Finset.univ.filter (fun i : Fin 18 => i.1 < 0) = ∅ := by ext i; simp
        rw [hE, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero, hP.2.1]
      | succ m ih =>
        intro hm
        have hIns : Finset.univ.filter (fun i : Fin 18 => i.1 < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter fun i : Fin 18 => i.1 < m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hi; by_cases hEq : i.1 = m; left; exact Fin.ext hEq; right; omega
          · rintro (rfl | hi); dsimp only; omega; omega
        have hNot : (⟨m, by omega⟩ : Fin 18) ∉ Finset.univ.filter (fun i : Fin 18 => i.1 < m) := by simp
        have hPrev := ih (by omega)
        unfold spinePos18 at hPrev ⊢
        rw [hIns, Finset.sum_insert hNot, Finset.sum_insert hNot]
        have h1 := congrArg Prod.fst hPrev; have h2 := congrArg Prod.snd hPrev
        dsimp only [stepOf] at h1 h2 ⊢
        have hIdx : (⟨2 * m + 2, by omega⟩ : Fin 37) = ⟨2 * (m + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hIdx]
        exact Prod.ext (by linarith) (by linarith)
    have hSumW : (∑ i : Fin 18, (stepOf f i).1) = w.1 ∧ (∑ i : Fin 18, (stepOf f i).2) = w.2 := by
      have h18 := hSpine 18 le_rfl
      rw [hP.2.2.1] at h18; unfold spinePos18 at h18
      have hF : Finset.univ.filter (fun i : Fin 18 => i.1 < 18) = Finset.univ := by ext i; simp [i.2]
      rw [hF] at h18
      have h1 := congrArg Prod.fst h18; have h2 := congrArg Prod.snd h18
      dsimp only [w] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
    have hPi : stepOf f ∈ Fintype.piFinset (fun _ : Fin 18 => openBox n) :=
      Fintype.mem_piFinset.mpr fun j => mem_openBox_iff.mpr ⟨by
        have h1 := (f ⟨2 * j.1 + 2, by omega⟩).1.2; have h2 := (f ⟨2 * j.1, by omega⟩).1.2
        dsimp [stepOf]; omega, by
        have h1 := (f ⟨2 * j.1 + 2, by omega⟩).2.2; have h2 := (f ⟨2 * j.1, by omega⟩).2.2
        dsimp [stepOf]; omega⟩
    have hBlock : ∀ m : Fin 9, det2 (stepOf f ⟨2 * m.1, by omega⟩) (stepOf f ⟨2 * m.1 + 1, by omega⟩) ≠ 0 := fun m hDet => by
      have hDist := hP.2.2.2.2.2.2.2 ⟨2 * m.1, by omega⟩ ⟨2 * m.1 + 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hCol1 : Collinear (((f ⟨2 * (2 * m.1), by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1), by omega⟩).2.1 : ℤ))
          (((f ⟨2 * (2 * m.1) + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1) + 2, by omega⟩).2.1 : ℤ))
          (((f ⟨2 * (2 * m.1 + 1), by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1 + 1), by omega⟩).2.1 : ℤ)) := by
        have hEq : (⟨2 * (2 * m.1) + 2, by omega⟩ : Fin 37) = ⟨2 * (2 * m.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hEq]; unfold Collinear; ring
      have hCol2 : Collinear (((f ⟨2 * (2 * m.1), by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1), by omega⟩).2.1 : ℤ))
          (((f ⟨2 * (2 * m.1) + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1) + 2, by omega⟩).2.1 : ℤ))
          (((f ⟨2 * (2 * m.1 + 1) + 2, by omega⟩).1.1 : ℤ), ((f ⟨2 * (2 * m.1 + 1) + 2, by omega⟩).2.1 : ℤ)) := by
        unfold det2 at hDet; unfold Collinear; dsimp [stepOf] at hDet ⊢
        have hEq : (⟨2 * (2 * m.1) + 2, by omega⟩ : Fin 37) = ⟨2 * (2 * m.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hEq] at hDet ⊢; linarith
      rcases hDist with hN1 | hN2; exact hN1 hCol1; exact hN2 hCol2
    have hEloAll : ∀ j : Fin 18, E_lo < (rInfVec (primVec (stepOf f j)) : ℝ) ∧ stepOf f j ≠ (0, 0) := fun j => by
      refine ⟨(hP.2.2.2.2.2.2.1 j).2, fun h0 => ?_⟩
      have hEq : f ⟨2 * j.1 + 2, by omega⟩ = f ⟨2 * j.1, by omega⟩ := Prod.ext
        (Fin.ext (by have := congrArg Prod.fst h0; dsimp [stepOf] at this; omega))
        (Fin.ext (by have := congrArg Prod.snd h0; dsimp [stepOf] at this; omega))
      have := hP.1 hEq; have := congrArg Fin.val this; dsimp at this; omega
    exact ⟨Finset.mem_filter.mpr ⟨hPi, hBlock, hSumW.1, hSumW.2⟩, hEloAll, fun p => hSpine p.1 (by omega)⟩
  -- Partition `G.card` by `u = stepOf f ∈ U18 n w`:
  have hGCardSum : stripPolyPathCount R0 E_lo P_v P_m x z =
      ∑ u ∈ U18 n w, ((G.filter fun f => stepOf f = u).card : ℝ) := by
    unfold stripPolyPathCount
    rw [← Nat.cast_sum]; congr 1
    exact Finset.card_eq_sum_card_fiberwise fun f hf => (hFInU18 f hf).1
  -- Per-`u` fiber upper and lower comparison against `p18Raw`'s summand:
  let rawTerm : (Fin 18 → ℤ × ℤ) → ℝ := fun u =>
    if ∀ j : Fin 18, E_lo < (rInfVec (primVec (u j)) : ℝ) ∧ u j ≠ (0, 0) then
      (∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
                             ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet)) *
      (∏ j : Fin 18, lineCardAt hn (spinePos18 x u j.1) (primVec (u j)) (P_m j))
    else 0
  -- Bad-fiber indicator bound for EVERY `u ∈ U18 n w`:
  have hPerU : ∀ u ∈ U18 n w,
      ((G.filter fun f => stepOf f = u).card : ℝ) ≤ rawTerm u ∧
      rawTerm u - ((G.filter fun f => stepOf f = u).card : ℝ) ≤
        (4 : ℝ) ^ 18 * (∑ j₁ : Fin 18, ∑ j₂ : Fin 18,
          if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) +
        (4 : ℝ) ^ 18 * (∑ p : Fin 19, ∑ q : Fin 19,
          if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
             rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                               ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
            ∏ j : Fin 18, K0 n E_lo (u j) else 0) +
        37 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 *
          ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
    intro u hu
    have huPi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
    have hK0P : 0 ≤ ∏ j : Fin 18, K0 n E_lo (u j) := Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _
    have h1_nn : 0 ≤ (4 : ℝ) ^ 18 * ∑ j₁ : Fin 18, ∑ j₂ : Fin 18,
        if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hK0P; exact le_rfl)
    have h2_nn : 0 ≤ (4 : ℝ) ^ 18 * ∑ p : Fin 19, ∑ q : Fin 19,
        if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
           rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                             ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
          ∏ j : Fin 18, K0 n E_lo (u j) else 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hK0P; exact le_rfl)
    have h3_nn : 0 ≤ 37 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 *
        ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
    have hNonnegRhs : 0 ≤
        (4 : ℝ) ^ 18 * (∑ j₁ : Fin 18, ∑ j₂ : Fin 18,
          if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) +
        (4 : ℝ) ^ 18 * (∑ p : Fin 19, ∑ q : Fin 19,
          if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
             rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                               ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
            ∏ j : Fin 18, K0 n E_lo (u j) else 0) +
        37 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 *
          ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by linarith [h1_nn, h2_nn, h3_nn]
    by_cases hEloU : ∀ j : Fin 18, E_lo < (rInfVec (primVec (u j)) : ℝ) ∧ u j ≠ (0, 0)
    · by_cases hMemV : ∀ j : Fin 17, (((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
          ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet
      · -- All spine vertices lie in `P_v j ⊆ [0, 1)²` and all steps have height `> E_lo`!
        have hVInBox : ∀ p : Fin 19,
            0 ≤ (spinePos18 x u p.1).1 ∧ (spinePos18 x u p.1).1 < (n : ℤ) ∧
            0 ≤ (spinePos18 x u p.1).2 ∧ (spinePos18 x u p.1).2 < (n : ℤ) := fun p => by
          by_cases hp0 : p.1 = 0
          · rw [hp0, (spinePos18_zero_and_18 x z hu).1]; exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr x.1.2, Nat.cast_nonneg _, Int.ofNat_lt.mpr x.2.2⟩
          · by_cases hp18 : p.1 = 18
            · rw [hp18, (spinePos18_zero_and_18 x z hu).2]; exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr z.1.2, Nat.cast_nonneg _, Int.ofNat_lt.mpr z.2.2⟩
            · have hj := (P_v ⟨p.1 - 1, by omega⟩).subset_unitSquare (by
                have hM := hMemV ⟨p.1 - 1, by omega⟩
                have hEq : (p.1 - 1) + 1 = p.1 := by omega
                simpa [hEq] using hM)
              refine ⟨?_, ?_, ?_, ?_⟩
              · exact_mod_cast ((div_nonneg_iff.mp hj.1.1).resolve_right (fun h => by linarith)).1
              · exact_mod_cast (div_lt_one hnPos).mp hj.1.2
              · exact_mod_cast ((div_nonneg_iff.mp hj.2.1).resolve_right (fun h => by linarith)).1
              · exact_mod_cast (div_lt_one hnPos).mp hj.2.2
        let vPt : Fin 19 → Fin n × Fin n := fun p =>
          (⟨(spinePos18 x u p.1).1.toNat, by have := hVInBox p; omega⟩,
           ⟨(spinePos18 x u p.1).2.toNat, by have := hVInBox p; omega⟩)
        have hvPtCast : ∀ p : Fin 19, ((vPt p).1.1 : ℤ) = (spinePos18 x u p.1).1 ∧
            ((vPt p).2.1 : ℤ) = (spinePos18 x u p.1).2 := fun p => by
          have hB := hVInBox p; exact ⟨Int.toNat_of_nonneg hB.1, Int.toNat_of_nonneg hB.2.2.1⟩
        let L : Fin 18 → Finset (Fin n × Fin n) := fun j =>
          scLinePtsDir (vPt ⟨j.1, by omega⟩) (primVec (u j)) (scLatticeCellPts n (P_m j).toSet)
        let M_box := Fintype.piFinset L
        have hRawEq : rawTerm u = (M_box.card : ℝ) := by
          dsimp only [rawTerm]
          rw [if_pos hEloU]
          have hProd1 : ∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
              ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet) = 1 :=
            Finset.prod_eq_one fun j _ => by unfold scInd; rw [if_pos (hMemV j)]
          rw [hProd1, one_mul]
          have hProd2 : ∏ j : Fin 18, lineCardAt hn (spinePos18 x u j.1) (primVec (u j)) (P_m j) =
              ∏ j : Fin 18, ((L j).card : ℝ) :=
            Finset.prod_congr rfl fun j _ => by
              unfold lineCardAt; rw [dif_pos (hVInBox ⟨j.1, by omega⟩)]
          rw [hProd2]; dsimp [M_box]; rw [Fintype.card_piFinset, Nat.cast_prod]
        have hCardL_le : ∀ j : Fin 18, ((L j).card : ℝ) ≤ 4 * K0 n E_lo (u j) := fun j =>
          scLinePtsDir_card_le_four_K0 hn (vPt ⟨j.1, by omega⟩) (huPi j) (hEloU j).2 (hEloU j).1 (P_m j)
        have hMboxLe : (M_box.card : ℝ) ≤ (4 : ℝ) ^ 18 * ∏ j : Fin 18, K0 n E_lo (u j) := by
          dsimp [M_box]; rw [Fintype.card_piFinset, Nat.cast_prod]
          calc ∏ j : Fin 18, ((L j).card : ℝ) ≤ ∏ j : Fin 18, (4 * K0 n E_lo (u j)) :=
                prod_le_prod_nonneg _ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hCardL_le j)
            _ = (4 : ℝ) ^ 18 * ∏ j : Fin 18, K0 n E_lo (u j) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        -- Injection `G.filter (stepOf · = u) → M_box`:
        let midOf : (Fin 37 → Fin n × Fin n) → (Fin 18 → Fin n × Fin n) := fun f j => f ⟨2 * j.1 + 1, by omega⟩
        have hMidInM : ∀ f ∈ G.filter (fun f => stepOf f = u), midOf f ∈ M_box := fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfU⟩
          have hP := (Finset.mem_filter.mp hfG).2
          have hSp := (hFInU18 f hfG).2.2
          rw [Fintype.mem_piFinset]; intro j
          have hEqVj : f ⟨2 * j.1, by omega⟩ = vPt ⟨j.1, by omega⟩ := by
            have hS := hSp ⟨j.1, by omega⟩; rw [hfU] at hS
            have hC1 := (hvPtCast ⟨j.1, by omega⟩).1
            have hC2 := (hvPtCast ⟨j.1, by omega⟩).2
            dsimp only at hC1 hC2 hS
            exact Prod.ext (Fin.ext (by have := congrArg Prod.fst hS; dsimp at this; omega))
              (Fin.ext (by have := congrArg Prod.snd hS; dsimp at this; omega))
          have hDetU : det2 (u j) (((f ⟨2 * j.1 + 1, by omega⟩).1.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).1.1 : ℤ),
              ((f ⟨2 * j.1 + 1, by omega⟩).2.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).2.1 : ℤ)) = 0 := by
            have hCol := (hP.2.2.2.2.2.2.1 j).1
            rw [← hEqVj]
            have hStepJ : u j = (((f ⟨2 * j.1 + 2, by omega⟩).1.1 : ℤ) - ((f ⟨2 * j.1, by omega⟩).1.1 : ℤ),
                ((f ⟨2 * j.1 + 2, by omega⟩).2.1 : ℤ) - ((f ⟨2 * j.1, by omega⟩).2.1 : ℤ)) := by
              rw [← hfU]
            rw [hStepJ]; unfold Collinear at hCol; unfold det2; dsimp only; linarith
          have hDetPrim : det2 (primVec (u j)) (((midOf f j).1.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).1.1 : ℤ),
              ((midOf f j).2.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).2.1 : ℤ)) = 0 := by
            have hgNe : (gcdVec (u j) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (gcdVec_pos_of_ne_zero (hEloU j).2).ne'
            have hMul := mul_primVec_eq (u j)
            have hEqD : (gcdVec (u j) : ℤ) * det2 (primVec (u j)) (((midOf f j).1.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).1.1 : ℤ),
                ((midOf f j).2.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).2.1 : ℤ)) = 0 := by
              have h1 := congrArg Prod.fst hMul; have h2 := congrArg Prod.snd hMul; dsimp at h1 h2
              unfold det2 at hDetU ⊢; dsimp only [midOf] at hDetU ⊢
              linear_combination hDetU + (((f ⟨2 * j.1 + 1, by omega⟩).2.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).2.1 : ℤ)) * h1 -
                (((f ⟨2 * j.1 + 1, by omega⟩).1.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).1.1 : ℤ)) * h2
            exact (mul_eq_zero.mp hEqD).resolve_left hgNe
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.2.2.2.2.1 j⟩, hDetPrim⟩
        have hMidInj : Set.InjOn midOf (G.filter fun f => stepOf f = u) := fun f₁ hf₁ f₂ hf₂ hEqM => by
          rcases Finset.mem_filter.mp hf₁ with ⟨hf₁G, hf₁U⟩
          rcases Finset.mem_filter.mp hf₂ with ⟨hf₂G, hf₂U⟩
          have hSp1 := (hFInU18 f₁ hf₁G).2.2; rw [hf₁U] at hSp1
          have hSp2 := (hFInU18 f₂ hf₂G).2.2; rw [hf₂U] at hSp2
          funext i
          rcases Nat.even_or_odd' i.1 with ⟨k, hk | hk⟩
          · have hIdx : i = ⟨2 * k, by omega⟩ := Fin.ext hk
            rw [hIdx]
            have h1 := hSp1 ⟨k, by omega⟩; have h2 := hSp2 ⟨k, by omega⟩
            have hEq := h1.symm.trans h2
            exact Prod.ext (Fin.ext (by have := congrArg Prod.fst hEq; dsimp at this; omega))
              (Fin.ext (by have := congrArg Prod.snd hEq; dsimp at this; omega))
          · have hIdx : i = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
            rw [hIdx]; exact congrFun hEqM ⟨k, by omega⟩
        have hUpper : ((G.filter fun f => stepOf f = u).card : ℝ) ≤ rawTerm u := by
          rw [hRawEq]; exact Nat.cast_le.mpr (Finset.card_le_card_of_injOn midOf hMidInM hMidInj)
        refine ⟨hUpper, ?_⟩
        -- Check whether spine `u` itself violates collinearity or Band-1 spine-spine:
        by_cases hSpineCol : ∃ j₁ j₂ : Fin 18, j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0
        · rcases hSpineCol with ⟨j₁, j₂, hNe, hDet⟩
          have hPick : (4 : ℝ) ^ 18 * ∏ j : Fin 18, K0 n E_lo (u j) ≤
              (4 : ℝ) ^ 18 * ∑ a : Fin 18, ∑ b : Fin 18,
                if a ≠ b ∧ det2 (u a) (u b) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hIn := Finset.single_le_sum (f := fun b : Fin 18 =>
              if j₁ ≠ b ∧ det2 (u j₁) (u b) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0)
              (fun b _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _; exact le_rfl) (Finset.mem_univ j₂)
            have hOut := Finset.single_le_sum (f := fun a : Fin 18 => ∑ b : Fin 18,
              if a ≠ b ∧ det2 (u a) (u b) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0)
              (fun a _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _; exact le_rfl) (Finset.mem_univ j₁)
            rw [if_pos ⟨hNe, hDet⟩] at hIn; exact le_trans hIn hOut
          have hG0 : (0 : ℝ) ≤ ((G.filter fun f => stepOf f = u).card : ℝ) := Nat.cast_nonneg _
          rw [hRawEq]; linarith [hMboxLe, hPick, h2_nn, h3_nn, hG0]
        · push Not at hSpineCol
          by_cases hSpineB1 : ∃ p q : Fin 19, p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
              rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                                ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0
          · rcases hSpineB1 with ⟨p, q, hpq, hNA, hB1⟩
            have hPick : (4 : ℝ) ^ 18 * ∏ j : Fin 18, K0 n E_lo (u j) ≤
                (4 : ℝ) ^ 18 * ∑ a : Fin 19, ∑ b : Fin 19,
                  if a.1 < b.1 ∧ ¬ (a.1 = 0 ∧ b.1 = 18) ∧
                     rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => a.1 ≤ i.1 ∧ i.1 < b.1), (u i).1,
                                       ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => a.1 ≤ i.1 ∧ i.1 < b.1), (u i).2)) ≤ R0 then
                    ∏ j : Fin 18, K0 n E_lo (u j) else 0 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hIn := Finset.single_le_sum (f := fun b : Fin 19 =>
                if p.1 < b.1 ∧ ¬ (p.1 = 0 ∧ b.1 = 18) ∧
                   rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < b.1), (u i).1,
                                     ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < b.1), (u i).2)) ≤ R0 then
                  ∏ j : Fin 18, K0 n E_lo (u j) else 0)
                (fun b _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _; exact le_rfl) (Finset.mem_univ q)
              have hOut := Finset.single_le_sum (f := fun a : Fin 19 => ∑ b : Fin 19,
                if a.1 < b.1 ∧ ¬ (a.1 = 0 ∧ b.1 = 18) ∧
                   rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => a.1 ≤ i.1 ∧ i.1 < b.1), (u i).1,
                                     ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => a.1 ≤ i.1 ∧ i.1 < b.1), (u i).2)) ≤ R0 then
                  ∏ j : Fin 18, K0 n E_lo (u j) else 0)
                (fun a _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _; exact le_rfl) (Finset.mem_univ p)
              rw [if_pos ⟨hpq, hNA, hB1⟩] at hIn; exact le_trans hIn hOut
            have hG0 : (0 : ℝ) ≤ ((G.filter fun f => stepOf f = u).card : ℝ) := Nat.cast_nonneg _
            rw [hRawEq]; linarith [hMboxLe, hPick, h1_nn, h3_nn, hG0]
          · -- Spine `u` is COMPLETELY clean! Every `m ∈ M_box` avoiding midpoint-spine and midpoint-midpoint Band-1 hits gives a valid `f ∈ G`!
            push Not at hSpineB1
            set M_bad_mv := Finset.univ.biUnion fun kp : Fin 18 × Fin 19 =>
              M_box.filter fun m => rInfVec (primVec (((m kp.1).1.1 : ℤ) - ((vPt kp.2).1.1 : ℤ),
                ((m kp.1).2.1 : ℤ) - ((vPt kp.2).2.1 : ℤ))) ≤ R0
            set M_bad_mm := Finset.univ.biUnion fun kk : Fin 18 × Fin 18 =>
              if kk.1 ≠ kk.2 then
                M_box.filter fun m => rInfVec (primVec (((m kk.1).1.1 : ℤ) - ((m kk.2).1.1 : ℤ),
                  ((m kk.1).2.1 : ℤ) - ((m kk.2).2.1 : ℤ))) ≤ R0
              else ∅
            set M_good := M_box \ (M_bad_mv ∪ M_bad_mm)
            -- Every `m ∈ M_good` reconstructs an `f ∈ G.filter (stepOf · = u)` with `midOf f = m`!
            have hGoodCardLe : M_good.card ≤ (G.filter fun f => stepOf f = u).card := by
              let recon : (Fin 18 → Fin n × Fin n) → (Fin 37 → Fin n × Fin n) := fun m i =>
                if hE : i.1 % 2 = 0 then vPt ⟨i.1 / 2, by omega⟩ else m ⟨i.1 / 2, by omega⟩
              refine Finset.card_le_card_of_injOn recon ?_ ?_
              · intro m hm
                rcases Finset.mem_sdiff.mp hm with ⟨hmBox, hmNotBad⟩
                have hmL := Fintype.mem_piFinset.mp hmBox
                have hNoMV : ∀ (k : Fin 18) (p : Fin 19),
                    R0 < rInfVec (primVec (((m k).1.1 : ℤ) - ((vPt p).1.1 : ℤ), ((m k).2.1 : ℤ) - ((vPt p).2.1 : ℤ))) := fun k p => by
                  by_contra hLe; push Not at hLe
                  exact hmNotBad (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(k, p), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hmBox, hLe⟩⟩))
                have hNoMM : ∀ (k₁ k₂ : Fin 18), k₁ ≠ k₂ →
                    R0 < rInfVec (primVec (((m k₁).1.1 : ℤ) - ((m k₂).1.1 : ℤ), ((m k₁).2.1 : ℤ) - ((m k₂).2.1 : ℤ))) := fun k₁ k₂ hNe => by
                  by_contra hLe; push Not at hLe
                  apply hmNotBad; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(k₁, k₂), Finset.mem_univ _, ?_⟩)
                  rw [if_pos hNe]; exact Finset.mem_filter.mpr ⟨hmBox, hLe⟩
                have hV0 : vPt 0 = x := Prod.ext
                  (Fin.ext (by have := (hvPtCast 0).1; rw [Fin.val_zero, (spinePos18_zero_and_18 x z hu).1] at this; omega))
                  (Fin.ext (by have := (hvPtCast 0).2; rw [Fin.val_zero, (spinePos18_zero_and_18 x z hu).1] at this; omega))
                have hV18 : vPt ⟨18, by omega⟩ = z := Prod.ext
                  (Fin.ext (by have := (hvPtCast ⟨18, by omega⟩).1; dsimp only at this; rw [(spinePos18_zero_and_18 x z hu).2] at this; omega))
                  (Fin.ext (by have := (hvPtCast ⟨18, by omega⟩).2; dsimp only at this; rw [(spinePos18_zero_and_18 x z hu).2] at this; omega))
                have hStepRecon : stepOf (recon m) = u := by
                  funext j; dsimp only [stepOf, recon]
                  have hE1 : (2 * j.1 + 2) % 2 = 0 := by omega
                  have hE2 : (2 * j.1) % 2 = 0 := by omega
                  rw [dif_pos hE1, dif_pos hE2]
                  have hD1 : (⟨(2 * j.1 + 2) / 2, by omega⟩ : Fin 19) = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have hD2 : (⟨(2 * j.1) / 2, by omega⟩ : Fin 19) = ⟨j.1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hD1, hD2, (hvPtCast ⟨j.1 + 1, by omega⟩).1, (hvPtCast ⟨j.1 + 1, by omega⟩).2,
                      (hvPtCast ⟨j.1, by omega⟩).1, (hvPtCast ⟨j.1, by omega⟩).2]
                  have hSub := spinePos18_sub_eq_sum x u (p := j.1) (q := j.1 + 1) (by omega)
                  have hSing : Finset.univ.filter (fun i : Fin 18 => j.1 ≤ i.1 ∧ i.1 < j.1 + 1) = {j} := by
                    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    exact ⟨fun h => Fin.ext (by omega), fun h => by subst h; omega⟩
                  rw [hSing, Finset.sum_singleton, Finset.sum_singleton] at hSub
                  exact hSub
                -- Check Band-1 for all distinct `(i, j)` except `{0, 36}`:
                have hAllB1 : ∀ i j : Fin 37, i ≠ j → ¬ ((i.1 = 0 ∨ i.1 = 36) ∧ (j.1 = 0 ∨ j.1 = 36)) →
                    R0 < rInfVec (primVec (((recon m j).1.1 : ℤ) - ((recon m i).1.1 : ℤ),
                                          ((recon m j).2.1 : ℤ) - ((recon m i).2.1 : ℤ))) := by
                  intro i j hij hNotEnd
                  dsimp only [recon]
                  split_ifs with hjE hiE hiE
                  · -- both even: spine vertices `vPt p`, `vPt q` (`p ≠ q`, not `{0, 18}`):
                    set p : Fin 19 := ⟨i.1 / 2, by omega⟩; set q : Fin 19 := ⟨j.1 / 2, by omega⟩
                    have hpqNe : p.1 ≠ q.1 := fun h => hij (Fin.ext (by dsimp [p, q] at h; omega))
                    rcases lt_or_gt_of_ne hpqNe with hLt | hGt
                    · have hNA : ¬ (p.1 = 0 ∧ q.1 = 18) := fun ⟨h1, h2⟩ => hNotEnd ⟨Or.inl (by dsimp [p] at h1; omega), Or.inr (by dsimp [q] at h2; omega)⟩
                      rw [(hvPtCast q).1, (hvPtCast q).2, (hvPtCast p).1, (hvPtCast p).2, spinePos18_sub_eq_sum x u hLt.le]
                      exact hSpineB1 p q hLt (fun h0 h18 => hNA ⟨h0, h18⟩)
                    · have hNA : ¬ (q.1 = 0 ∧ p.1 = 18) := fun ⟨h1, h2⟩ => hNotEnd ⟨Or.inr (by dsimp [p] at h2; omega), Or.inl (by dsimp [q] at h1; omega)⟩
                      rw [(hvPtCast q).1, (hvPtCast q).2, (hvPtCast p).1, (hvPtCast p).2]
                      have hNeg : ((spinePos18 x u q.1).1 - (spinePos18 x u p.1).1, (spinePos18 x u q.1).2 - (spinePos18 x u p.1).2) =
                          (-((spinePos18 x u p.1).1 - (spinePos18 x u q.1).1), -((spinePos18 x u p.1).2 - (spinePos18 x u q.1).2)) :=
                        Prod.ext (by ring) (by ring)
                      rw [hNeg, rInfVec_primVec_neg ((spinePos18 x u p.1).1 - (spinePos18 x u q.1).1, (spinePos18 x u p.1).2 - (spinePos18 x u q.1).2),
                          spinePos18_sub_eq_sum x u hGt.le]
                      exact hSpineB1 q p hGt (fun h0 h18 => hNA ⟨h0, h18⟩)
                  · -- `j` even (`vPt`), `i` odd (`m`):
                    have hNeg : (((vPt ⟨j.1 / 2, by omega⟩).1.1 : ℤ) - ((m ⟨i.1 / 2, by omega⟩).1.1 : ℤ),
                        ((vPt ⟨j.1 / 2, by omega⟩).2.1 : ℤ) - ((m ⟨i.1 / 2, by omega⟩).2.1 : ℤ)) =
                        (-(((m ⟨i.1 / 2, by omega⟩).1.1 : ℤ) - ((vPt ⟨j.1 / 2, by omega⟩).1.1 : ℤ)),
                         -(((m ⟨i.1 / 2, by omega⟩).2.1 : ℤ) - ((vPt ⟨j.1 / 2, by omega⟩).2.1 : ℤ))) :=
                      Prod.ext (by ring) (by ring)
                    rw [hNeg, rInfVec_primVec_neg (((m ⟨i.1 / 2, by omega⟩).1.1 : ℤ) - ((vPt ⟨j.1 / 2, by omega⟩).1.1 : ℤ),
                        ((m ⟨i.1 / 2, by omega⟩).2.1 : ℤ) - ((vPt ⟨j.1 / 2, by omega⟩).2.1 : ℤ))]
                    exact hNoMV ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩
                  · -- `j` odd (`m`), `i` even (`vPt`):
                    exact hNoMV ⟨j.1 / 2, by omega⟩ ⟨i.1 / 2, by omega⟩
                  · -- both odd (`m`):
                    have hkNe : (⟨j.1 / 2, by omega⟩ : Fin 18) ≠ ⟨i.1 / 2, by omega⟩ := fun h =>
                      hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                    exact hNoMM ⟨j.1 / 2, by omega⟩ ⟨i.1 / 2, by omega⟩ hkNe
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hStepRecon⟩
                refine ⟨?_, ?_, ?_, ?_, ?_, hAllB1, ?_, ?_⟩
                · -- Injectivity of `recon m`:
                  intro i j hEq; by_contra hij
                  by_cases hEnd : (i.1 = 0 ∨ i.1 = 36) ∧ (j.1 = 0 ∨ j.1 = 36)
                  · rcases hEnd with ⟨hi0 | hi36, hj0 | hj36⟩
                    · exact hij (Fin.ext (by omega))
                    · have hI : i = 0 := Fin.ext hi0; have hJ : j = ⟨36, by omega⟩ := Fin.ext hj36
                      have hV18' : vPt 18 = z := hV18
                      rw [hI, hJ] at hEq; dsimp [recon] at hEq; rw [hV0, hV18'] at hEq; exact hxz hEq
                    · have hI : i = ⟨36, by omega⟩ := Fin.ext hi36; have hJ : j = 0 := Fin.ext hj0
                      have hV18' : vPt 18 = z := hV18
                      rw [hI, hJ] at hEq; dsimp [recon] at hEq; rw [hV0, hV18'] at hEq; exact hxz hEq.symm
                    · exact hij (Fin.ext (by omega))
                  · have hB := hAllB1 i j hij hEnd
                    rw [hEq] at hB; simp [rInfVec, primVec] at hB
                · dsimp [recon]; exact hV0
                · dsimp [recon]; exact hV18
                · intro j; dsimp [recon]
                  have hE : (2 * (j.1 + 1)) % 2 = 0 := by omega
                  rw [dif_pos hE]
                  have hD : (⟨(2 * (j.1 + 1)) / 2, by omega⟩ : Fin 19) = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hD]
                  have hC := hvPtCast ⟨j.1 + 1, by omega⟩
                  have h1 : ((vPt ⟨j.1 + 1, by omega⟩).1.1 : ℝ) = ((spinePos18 x u (j.1 + 1)).1 : ℝ) := by exact_mod_cast hC.1
                  have h2 : ((vPt ⟨j.1 + 1, by omega⟩).2.1 : ℝ) = ((spinePos18 x u (j.1 + 1)).2 : ℝ) := by exact_mod_cast hC.2
                  rw [h1, h2]; exact hMemV j
                · intro j; dsimp [recon]
                  have hO : (2 * j.1 + 1) % 2 ≠ 0 := by omega
                  rw [dif_neg hO]
                  have hD : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin 18) = j := Fin.ext (by dsimp; omega)
                  rw [hD]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hmL j)).1).2
                · intro j
                  have hSj := congrFun hStepRecon j; dsimp only [stepOf] at hSj
                  refine ⟨?_, ?_⟩
                  · have hDetM := (Finset.mem_filter.mp (hmL j)).2
                    have hMul := mul_primVec_eq (u j)
                    have hDetU : det2 (u j) (((m j).1.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).1.1 : ℤ),
                        ((m j).2.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).2.1 : ℤ)) = 0 := by
                      have h1 := congrArg Prod.fst hMul; have h2 := congrArg Prod.snd hMul; dsimp at h1 h2
                      unfold det2 at hDetM ⊢; dsimp only at hDetM ⊢
                      linear_combination (gcdVec (u j) : ℤ) * hDetM -
                        (((m j).2.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).2.1 : ℤ)) * h1 +
                        (((m j).1.1 : ℤ) - ((vPt ⟨j.1, by omega⟩).1.1 : ℤ)) * h2
                    have hE0 : (2 * j.1) % 2 = 0 := by omega
                    have hO1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
                    have hE2 : (2 * j.1 + 2) % 2 = 0 := by omega
                    have hD0 : (⟨(2 * j.1) / 2, by omega⟩ : Fin 19) = ⟨j.1, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hD1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin 18) = j := Fin.ext (by dsimp; omega)
                    have hD2 : (⟨(2 * j.1 + 2) / 2, by omega⟩ : Fin 19) = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hS1 := congrArg Prod.fst hSj; have hS2 := congrArg Prod.snd hSj; dsimp only at hS1 hS2
                    dsimp only [recon] at hS1 hS2 ⊢
                    rw [dif_pos hE2, dif_pos hE0, hD2, hD0] at hS1 hS2
                    rw [dif_pos hE2, dif_pos hE0, dif_neg hO1, hD2, hD0, hD1]
                    unfold Collinear; unfold det2 at hDetU; dsimp only at hDetU ⊢
                    rw [← hS1, ← hS2] at hDetU; linarith
                  · rw [hSj]; exact (hEloU j).1
                · intro j₁ j₂ hjNe
                  by_contra hBoth; push Not at hBoth
                  have hS1 := congrFun hStepRecon j₁; have hS2 := congrFun hStepRecon j₂
                  dsimp only [stepOf] at hS1 hS2
                  have hDet0 : det2 (u j₁) (u j₂) = 0 := by
                    rw [← hS1, ← hS2]
                    unfold Collinear at hBoth; unfold det2; dsimp only
                    linarith [hBoth.1, hBoth.2]
                  exact hSpineCol j₁ j₂ hjNe hDet0
              · intro m₁ _ m₂ _ hEq
                funext j
                have h := congrFun hEq ⟨2 * j.1 + 1, by omega⟩
                dsimp only [recon] at h
                have hO : (2 * j.1 + 1) % 2 ≠ 0 := by omega
                rw [dif_neg hO, dif_neg hO] at h
                have hD : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin 18) = j := Fin.ext (by dsimp; omega)
                rwa [hD] at h
            -- Bound `(M_bad_mv ∪ M_bad_mm).card` using `card_linePts_band1_hit_le`!
            have hR0LtJ : ∀ j : Fin 18, R0 < rInfVec (primVec (u j)) := fun j => by
              have h1 := lt_trans hR0Lt (hEloU j).1; exact_mod_cast h1
            have hPerK : ∀ (k : Fin 18) (q : Fin n × Fin n),
                ((M_box.filter fun m => rInfVec (primVec (((m k).1.1 : ℤ) - (q.1.1 : ℤ), ((m k).2.1 : ℤ) - (q.2.1 : ℤ))) ≤ R0).card : ℝ) ≤
                (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := fun k q => by
              let LkBad := (L k).filter fun w => rInfVec (primVec ((w.1.1 : ℤ) - (q.1.1 : ℤ), (w.2.1 : ℤ) - (q.2.1 : ℤ))) ≤ R0
              have hLkCard : LkBad.card ≤ (2 * R0 + 1) ^ 2 + 1 :=
                card_linePts_band1_hit_le (vPt ⟨k.1, by omega⟩) q (isPrimitiveVec_primVec (hEloU k).2) (hR0LtJ k) (L k)
                  (fun w hw => (Finset.mem_filter.mp hw).2)
              have hFiltEq : (M_box.filter fun m => rInfVec (primVec (((m k).1.1 : ℤ) - (q.1.1 : ℤ), ((m k).2.1 : ℤ) - (q.2.1 : ℤ))) ≤ R0).card =
                  LkBad.card * ∏ j ∈ Finset.univ.erase k, (L j).card :=
                card_piFinset_filter_coord L k (fun w => rInfVec (primVec ((w.1.1 : ℤ) - (q.1.1 : ℤ), (w.2.1 : ℤ) - (q.2.1 : ℤ))) ≤ R0)
              rw [hFiltEq, Nat.cast_mul, Nat.cast_prod]
              have hProdLe : ∏ j ∈ Finset.univ.erase k, ((L j).card : ℝ) ≤ (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
                calc ∏ j ∈ Finset.univ.erase k, ((L j).card : ℝ) ≤ ∏ j ∈ Finset.univ.erase k, (4 * K0 n E_lo (u j)) :=
                      prod_le_prod_nonneg _ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hCardL_le j)
                  _ = (4 : ℝ) ^ (Finset.univ.erase k).card * ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
                      rw [Finset.prod_mul_distrib, Finset.prod_const]
                  _ = (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
                      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
              have hLkCast : (LkBad.card : ℝ) ≤ ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1 := by exact_mod_cast hLkCard
              calc (LkBad.card : ℝ) * ∏ j ∈ Finset.univ.erase k, ((L j).card : ℝ)
                  ≤ (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * ((4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j)) :=
                    mul_le_mul hLkCast hProdLe (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
                _ = _ := by ring
            have hPerKK : ∀ (k₁ k₂ : Fin 18), k₁ ≠ k₂ →
                ((M_box.filter fun m => rInfVec (primVec (((m k₁).1.1 : ℤ) - ((m k₂).1.1 : ℤ), ((m k₁).2.1 : ℤ) - ((m k₂).2.1 : ℤ))) ≤ R0).card : ℝ) ≤
                (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k₁, K0 n E_lo (u j) := fun k₁ k₂ hNe => by
              have hNat : (M_box.filter fun m => rInfVec (primVec (((m k₁).1.1 : ℤ) - ((m k₂).1.1 : ℤ), ((m k₁).2.1 : ℤ) - ((m k₂).2.1 : ℤ))) ≤ R0).card ≤
                  ((2 * R0 + 1) ^ 2 + 1) * ∏ j ∈ Finset.univ.erase k₁, (L j).card :=
                card_piFinset_filter_pair_le L hNe
                  (fun w q => rInfVec (primVec ((w.1.1 : ℤ) - (q.1.1 : ℤ), (w.2.1 : ℤ) - (q.2.1 : ℤ))) ≤ R0)
                  (fun q => card_linePts_band1_hit_le (vPt ⟨k₁.1, by omega⟩) q (isPrimitiveVec_primVec (hEloU k₁).2) (hR0LtJ k₁) (L k₁)
                    (fun w hw => (Finset.mem_filter.mp hw).2))
              have hProdLe : ∏ j ∈ Finset.univ.erase k₁, ((L j).card : ℝ) ≤ (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k₁, K0 n E_lo (u j) := by
                calc ∏ j ∈ Finset.univ.erase k₁, ((L j).card : ℝ) ≤ ∏ j ∈ Finset.univ.erase k₁, (4 * K0 n E_lo (u j)) :=
                      prod_le_prod_nonneg _ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hCardL_le j)
                  _ = (4 : ℝ) ^ (Finset.univ.erase k₁).card * ∏ j ∈ Finset.univ.erase k₁, K0 n E_lo (u j) := by
                      rw [Finset.prod_mul_distrib, Finset.prod_const]
                  _ = (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k₁, K0 n E_lo (u j) := by
                      rw [Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ, Fintype.card_fin]
              have hCast : ((M_box.filter fun m => rInfVec (primVec (((m k₁).1.1 : ℤ) - ((m k₂).1.1 : ℤ), ((m k₁).2.1 : ℤ) - ((m k₂).2.1 : ℤ))) ≤ R0).card : ℝ) ≤
                  (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * ∏ j ∈ Finset.univ.erase k₁, ((L j).card : ℝ) := by
                have hR : ((M_box.filter fun m => rInfVec (primVec (((m k₁).1.1 : ℤ) - ((m k₂).1.1 : ℤ), ((m k₁).2.1 : ℤ) - ((m k₂).2.1 : ℤ))) ≤ R0).card : ℝ) ≤
                    ((((2 * R0 + 1) ^ 2 + 1) * ∏ j ∈ Finset.univ.erase k₁, (L j).card : ℕ) : ℝ) := Nat.cast_le.mpr hNat
                simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod] using hR
              calc _ ≤ (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * ∏ j ∈ Finset.univ.erase k₁, ((L j).card : ℝ) := hCast
                _ ≤ (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * ((4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k₁, K0 n E_lo (u j)) :=
                    mul_le_mul_of_nonneg_left hProdLe (by positivity)
                _ = _ := by ring
            have hMVCard : (M_bad_mv.card : ℝ) ≤ 19 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 *
                ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
              have h1 : (M_bad_mv.card : ℝ) ≤ ∑ kp : Fin 18 × Fin 19,
                  ((M_box.filter fun m => rInfVec (primVec (((m kp.1).1.1 : ℤ) - ((vPt kp.2).1.1 : ℤ),
                    ((m kp.1).2.1 : ℤ) - ((vPt kp.2).2.1 : ℤ))) ≤ R0).card : ℝ) := by
                rw [← Nat.cast_sum]; exact Nat.cast_le.mpr Finset.card_biUnion_le
              calc (M_bad_mv.card : ℝ)
                  ≤ ∑ kp : Fin 18 × Fin 19, (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase kp.1, K0 n E_lo (u j) :=
                    le_trans h1 (Finset.sum_le_sum fun kp _ => hPerK kp.1 (vPt kp.2))
                _ = ∑ k : Fin 18, ∑ _p : Fin 19, (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) :=
                    Fintype.sum_prod_type _
                _ = 19 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
                    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
                    push_cast; ring
            have hMMCard : (M_bad_mm.card : ℝ) ≤ 18 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 *
                ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
              have h1 : (M_bad_mm.card : ℝ) ≤ ∑ kk : Fin 18 × Fin 18,
                  ((if kk.1 ≠ kk.2 then M_box.filter fun m => rInfVec (primVec (((m kk.1).1.1 : ℤ) - ((m kk.2).1.1 : ℤ),
                    ((m kk.1).2.1 : ℤ) - ((m kk.2).2.1 : ℤ))) ≤ R0 else ∅).card : ℝ) := by
                rw [← Nat.cast_sum]; exact Nat.cast_le.mpr Finset.card_biUnion_le
              calc (M_bad_mm.card : ℝ)
                  ≤ ∑ kk : Fin 18 × Fin 18, (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase kk.1, K0 n E_lo (u j) :=
                    le_trans h1 (Finset.sum_le_sum fun kk _ => by
                      split_ifs with hNe
                      · exact hPerKK kk.1 kk.2 hNe
                      · rw [Finset.card_empty, Nat.cast_zero]
                        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _))
                _ = ∑ k : Fin 18, ∑ _k₂ : Fin 18, (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) :=
                    Fintype.sum_prod_type _
                _ = 18 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
                    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
                    push_cast; ring
            have hDiffCard : (M_box.card : ℝ) - (M_good.card : ℝ) ≤ (M_bad_mv.card : ℝ) + (M_bad_mm.card : ℝ) := by
              have hS1 : M_box.card ≤ M_good.card + (M_bad_mv ∪ M_bad_mm).card := by
                have hSub : M_box ⊆ M_good ∪ (M_bad_mv ∪ M_bad_mm) := fun m hm => by
                  by_cases hB : m ∈ M_bad_mv ∪ M_bad_mm
                  · exact Finset.mem_union_right _ hB
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, hB⟩)
                exact le_trans (Finset.card_le_card hSub) (Finset.card_union_le _ _)
              have hS2 : (M_bad_mv ∪ M_bad_mm).card ≤ M_bad_mv.card + M_bad_mm.card := Finset.card_union_le _ _
              have hCast : (M_box.card : ℝ) ≤ (M_good.card : ℝ) + (M_bad_mv.card : ℝ) + (M_bad_mm.card : ℝ) := by
                exact_mod_cast (by omega : M_box.card ≤ M_good.card + M_bad_mv.card + M_bad_mm.card)
              linarith
            have hGCast : (M_good.card : ℝ) ≤ ((G.filter fun f => stepOf f = u).card : ℝ) := Nat.cast_le.mpr hGoodCardLe
            have hPos1 : 0 ≤ (4 : ℝ) ^ 18 * (∑ j₁ : Fin 18, ∑ j₂ : Fin 18,
                if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) :=
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _; exact le_rfl)
            have hPos2 : 0 ≤ (4 : ℝ) ^ 18 * (∑ p : Fin 19, ∑ q : Fin 19,
                if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
                   rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                                     ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
                  ∏ j : Fin 18, K0 n E_lo (u j) else 0) :=
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _; exact le_rfl)
            rw [hRawEq]; linarith [hDiffCard, hGCast, hMVCard, hMMCard, hPos1, hPos2]
      · -- Some `j : Fin 17` fails `spinePos18 ∈ P_v j`: BOTH `rawTerm u = 0` AND fiber is empty!
        push Not at hMemV; rcases hMemV with ⟨j₀, hj₀⟩
        have hRaw0 : rawTerm u = 0 := by
          dsimp only [rawTerm]; rw [if_pos hEloU]
          have hP0 : ∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
              ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) (by unfold scInd; exact if_neg hj₀)
          rw [hP0, zero_mul]
        have hFib0 : (G.filter fun f => stepOf f = u) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
          rcases Finset.mem_filter.mp hf with ⟨hfG, hfU⟩
          have hP := (Finset.mem_filter.mp hfG).2
          have hSp := (hFInU18 f hfG).2.2 ⟨j₀.1 + 1, by omega⟩; rw [hfU] at hSp
          have h1 : ((spinePos18 x u (j₀.1 + 1)).1 : ℝ) = ((f ⟨2 * (j₀.1 + 1), by omega⟩).1.1 : ℝ) := by
            have := congrArg Prod.fst hSp; exact_mod_cast this
          have h2 : ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) = ((f ⟨2 * (j₀.1 + 1), by omega⟩).2.1 : ℝ) := by
            have := congrArg Prod.snd hSp; exact_mod_cast this
          rw [h1, h2] at hj₀; exact hj₀ (hP.2.2.2.1 j₀)
        rw [hRaw0, hFib0, Finset.card_empty, Nat.cast_zero, sub_zero]
        exact ⟨le_rfl, hNonnegRhs⟩
    · -- Some `j : Fin 18` fails `E_lo < rInfVec` or `u j ≠ 0`: BOTH `rawTerm u = 0` AND fiber is empty!
      have hRaw0 : rawTerm u = 0 := by dsimp only [rawTerm]; exact if_neg hEloU
      have hFib0 : (G.filter fun f => stepOf f = u) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf => by
        rcases Finset.mem_filter.mp hf with ⟨hfG, hfU⟩
        exact hEloU (hfU ▸ (hFInU18 f hfG).2.1)
      rw [hRaw0, hFib0, Finset.card_empty, Nat.cast_zero, sub_zero]
      exact ⟨le_rfl, hNonnegRhs⟩
  -- Sum `hPerU` over `u ∈ U18 n w` and apply (C3), (C4), (C1)!
  change 0 ≤ (∑ u ∈ U18 n w, rawTerm u) - stripPolyPathCount R0 E_lo P_v P_m x z ∧
      (∑ u ∈ U18 n w, rawTerm u) - stripPolyPathCount R0 E_lo P_v P_m x z ≤ _
  rw [hGCardSum, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun u hu => sub_nonneg.mpr (hPerU u hu).1, ?_⟩
  have hSumLe : ∑ u ∈ U18 n w, (rawTerm u - ((G.filter fun f => stepOf f = u).card : ℝ)) ≤
      (4 : ℝ) ^ 18 * (∑ j₁ : Fin 18, ∑ j₂ : Fin 18, ∑ u ∈ U18 n w,
        if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) +
      (4 : ℝ) ^ 18 * (∑ p : Fin 19, ∑ q : Fin 19, ∑ u ∈ U18 n w,
        if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
           rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                             ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
          ∏ j : Fin 18, K0 n E_lo (u j) else 0) +
      37 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 *
        ∑ k : Fin 18, ∑ u ∈ U18 n w, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
    calc _ ≤ ∑ u ∈ U18 n w,
              ((4 : ℝ) ^ 18 * (∑ j₁ : Fin 18, ∑ j₂ : Fin 18,
                if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) +
               (4 : ℝ) ^ 18 * (∑ p : Fin 19, ∑ q : Fin 19,
                if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
                   rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                                     ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
                  ∏ j : Fin 18, K0 n E_lo (u j) else 0) +
               37 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 *
                ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j)) :=
          Finset.sum_le_sum fun u hu => (hPerU u hu).2
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
          · exact congrArg ((4 : ℝ) ^ 18 * ·) (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm)
          · exact congrArg ((4 : ℝ) ^ 18 * ·) (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_comm)
          · exact congrArg (37 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * ·) Finset.sum_comm
  -- Bound the 3 sums using (C3), (C4), (C1):
  have hS1 : (4 : ℝ) ^ 18 * (∑ j₁ : Fin 18, ∑ j₂ : Fin 18, ∑ u ∈ U18 n w,
        if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) ≤
      C_all * T18 * ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2) := by
    have hEach : ∀ j₁ j₂ : Fin 18,
        (∑ u ∈ U18 n w, if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) ≤
        (C_all * B ^ 14 / ((n : ℝ) ^ 2)) * (12 * B) ^ 2 * (48 * (n : ℝ) ^ 4 / E_lo ^ 2) := fun j₁ j₂ => by
      by_cases hNe : j₁ ≠ j₂
      · simp_rw [show ∀ (u : Fin 18 → ℤ × ℤ),
            (if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) =
            (if det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) from
            fun u => by simp [hNe]]
        have hC3 := sum_U18_collinear_pair_le hn hElo w hNe hB7
        have hEqB : 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) = 12 * B := by dsimp [B]; ring
        rw [hEqB] at hC3; exact hC3
      · simp [hNe]; positivity
    have hSum324 : (∑ j₁ : Fin 18, ∑ j₂ : Fin 18, ∑ u ∈ U18 n w,
        if j₁ ≠ j₂ ∧ det2 (u j₁) (u j₂) = 0 then ∏ j : Fin 18, K0 n E_lo (u j) else 0) ≤
        324 * ((C_all * B ^ 14 / ((n : ℝ) ^ 2)) * (12 * B) ^ 2 * (48 * (n : ℝ) ^ 4 / E_lo ^ 2)) := by
      calc _ ≤ ∑ _j₁ : Fin 18, ∑ _j₂ : Fin 18, ((C_all * B ^ 14 / ((n : ℝ) ^ 2)) * (12 * B) ^ 2 * (48 * (n : ℝ) ^ 4 / E_lo ^ 2)) :=
            Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => hEach j₁ j₂
        _ = _ := by simp [Finset.sum_const]; ring
    have h1Log2 : (1 : ℝ) ≤ (1 + Real.log (n : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
    have hEq1 : (4 : ℝ) ^ 18 * (324 * ((C_all * B ^ 14 / ((n : ℝ) ^ 2)) * (12 * B) ^ 2 * (48 * (n : ℝ) ^ 4 / E_lo ^ 2))) *
        (1 + Real.log (n : ℝ)) ^ 2 = C_all * T18 * ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2) := by
      dsimp [T18, B]; field_simp [hnPos.ne', hEloPos.ne']; try ring
    have hLe2 : (4 : ℝ) ^ 18 * (324 * ((C_all * B ^ 14 / ((n : ℝ) ^ 2)) * (12 * B) ^ 2 * (48 * (n : ℝ) ^ 4 / E_lo ^ 2))) ≤
        C_all * T18 * ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2) := by
      rw [← hEq1]; exact le_mul_of_one_le_right (by positivity) h1Log2
    exact le_trans (mul_le_mul_of_nonneg_left hSum324 (by positivity)) hLe2
  have hS2 : (4 : ℝ) ^ 18 * (∑ p : Fin 19, ∑ q : Fin 19, ∑ u ∈ U18 n w,
        if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
           rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                             ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
          ∏ j : Fin 18, K0 n E_lo (u j) else 0) ≤
      C_all * T18 * ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ)))) := by
    have hEach : ∀ p q : Fin 19,
        (∑ u ∈ U18 n w, if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
           rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                             ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
          ∏ j : Fin 18, K0 n E_lo (u j) else 0) ≤
        19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 * C_all * B ^ 17 / E_lo := fun p q => by
      by_cases hC : p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18)
      · simp_rw [show ∀ (u : Fin 18 → ℤ × ℤ), (if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
            rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                              ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
            ∏ j : Fin 18, K0 n E_lo (u j) else 0) =
          (if rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                                ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
            ∏ j : Fin 18, K0 n E_lo (u j) else 0) from fun u => by
              by_cases hR : rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                                              ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0
              · rw [if_pos ⟨hC.1, hC.2, hR⟩, if_pos hR]
              · rw [if_neg (fun h => hR h.2.2), if_neg hR]]
        exact sum_U18_subsum_band1_le hn hElo R0 w hC.1 (by omega) hC.2 hCall hB4
      · simp_rw [show ∀ (u : Fin 18 → ℤ × ℤ), (if p.1 < q.1 ∧ ¬ (p.1 = 0 ∧ q.1 = 18) ∧
            rInfVec (primVec (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).1,
                              ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => p.1 ≤ i.1 ∧ i.1 < q.1), (u i).2)) ≤ R0 then
            ∏ j : Fin 18, K0 n E_lo (u j) else 0) = 0 from fun u => if_neg (fun h => hC ⟨h.1, h.2.1⟩)]
        rw [Finset.sum_const_zero]; positivity
    calc _ ≤ (4 : ℝ) ^ 18 * ∑ _p : Fin 19, ∑ _q : Fin 19,
              (19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 * C_all * B ^ 17 / E_lo) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hEach p q) (by positivity)
      _ = C_all * T18 * ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ)))) := by
          simp [Finset.sum_const]; dsimp [T18, B]; field_simp [hnPos.ne', hEloPos.ne', h1LogPos.ne']; try ring
  have hS3 : 37 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 *
        (∑ k : Fin 18, ∑ u ∈ U18 n w, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j)) ≤
      C_all * T18 * (666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) := by
    have hBox4n : ((openBox n).card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := openBox_card_le_four_sq hn
    have hEachK : ∀ k : Fin 18, ∑ u ∈ U18 n w, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) ≤
        (C_all * B ^ 16 / ((n : ℝ) ^ 2)) * (12 * B) * (4 * (n : ℝ) ^ 2) := fun k => by
      have hC1 := sum_U18_replace_one_step_le hn E_lo w k (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hB8
      simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hC1
      have hEq1 : 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) = 12 * B := by dsimp [B]; ring
      rw [hEq1] at hC1
      exact le_trans hC1 (mul_le_mul_of_nonneg_left hBox4n (by positivity))
    calc _ ≤ 37 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 *
              ∑ _k : Fin 18, ((C_all * B ^ 16 / ((n : ℝ) ^ 2)) * (12 * B) * (4 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hEachK k) (by positivity)
      _ = C_all * T18 * (666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) := by
          simp [Finset.sum_const]; dsimp [T18, B]; field_simp [hnPos.ne', h1LogPos.ne']; try ring
  linarith [hSumLe, hS1, hS2, hS3, show C_all * T18 *
      ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2 +
       (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) +
       666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) =
    C_all * T18 * ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2) +
    C_all * T18 * ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ)))) +
    C_all * T18 * (666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) by ring]

/-- **Step 3E-2 (`abs_p18Raw_sub_chord_le`)**:
    Replaces every discrete lattice-line chord count `(scLinePtsDir ...).card` by `K0 * chordLen`,
    incurring error `O(1 / (1 + ln n)) * T_{18}` via `scLinePtsDir_card_sub_K0_chordLen_le_three` + `(C1)`! -/
lemma abs_p18Raw_sub_chord_le {n : ℕ} (hn : 1 ≤ n) {E_lo : ℝ} (hElo : 1 ≤ E_lo)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly) (x z : Fin n × Fin n)
    {C_all : ℝ} (hCall : 0 ≤ C_all)
    (hB8 : ∀ z' : ℤ × ℤ, realConvK0 n E_lo 8 z' ≤ C_all * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 16 / ((n : ℝ) ^ 2)) :
    let B : ℝ := (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))
    let T18 : ℝ := B ^ 18 / ((n : ℝ) ^ 2)
    |p18Raw hn E_lo P_v P_m x z - p18Chord E_lo P_v P_m x z| ≤
      C_all * T18 * (18 * 3 * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) := by
  intro B T18
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have h1LogPos : 0 < 1 + Real.log (n : ℝ) := by linarith
  set w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
  unfold p18Raw p18Chord; dsimp only
  rw [← Finset.sum_sub_distrib]
  have hPerU : ∀ u ∈ U18 n w,
      |(if ∀ j : Fin 18, E_lo < (rInfVec (primVec (u j)) : ℝ) ∧ u j ≠ (0, 0) then
          (∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
                                 ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet)) *
          (∏ j : Fin 18, lineCardAt hn (spinePos18 x u j.1) (primVec (u j)) (P_m j))
        else 0) -
       (∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
                              ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet)) *
       (∏ j : Fin 18, K0 n E_lo (u j) *
         chordLen (P_m j).toSet (((spinePos18 x u j.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.1).2 : ℝ) / (n : ℝ)) (primVec (u j)))| ≤
      3 * (4 : ℝ) ^ 17 * ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
    intro u hu
    have huPi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
    by_cases hEloU : ∀ j : Fin 18, E_lo < (rInfVec (primVec (u j)) : ℝ) ∧ u j ≠ (0, 0)
    · rw [if_pos hEloU]
      by_cases hMemV : ∀ j : Fin 17, (((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
          ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet
      · have hProd1 : ∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
            ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet) = 1 :=
          Finset.prod_eq_one fun j _ => by unfold scInd; rw [if_pos (hMemV j)]
        rw [hProd1, one_mul, one_mul]
        have hVInBox : ∀ j : Fin 18,
            0 ≤ (spinePos18 x u j.1).1 ∧ (spinePos18 x u j.1).1 < (n : ℤ) ∧
            0 ≤ (spinePos18 x u j.1).2 ∧ (spinePos18 x u j.1).2 < (n : ℤ) := fun j => by
          by_cases hj0 : j.1 = 0
          · rw [hj0, (spinePos18_zero_and_18 x z hu).1]; exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr x.1.2, Nat.cast_nonneg _, Int.ofNat_lt.mpr x.2.2⟩
          · have hBox := (P_v ⟨j.1 - 1, by omega⟩).subset_unitSquare (by
              have hM := hMemV ⟨j.1 - 1, by omega⟩
              dsimp only at hM
              have hEq : j.1 - 1 + 1 = j.1 := by omega
              rwa [hEq] at hM)
            exact ⟨by exact_mod_cast ((div_nonneg_iff.mp hBox.1.1).resolve_right (fun h => by linarith)).1,
              by exact_mod_cast (div_lt_one hnPos).mp hBox.1.2,
              by exact_mod_cast ((div_nonneg_iff.mp hBox.2.1).resolve_right (fun h => by linarith)).1,
              by exact_mod_cast (div_lt_one hnPos).mp hBox.2.2⟩
        have hEach : ∀ j : Fin 18,
            |lineCardAt hn (spinePos18 x u j.1) (primVec (u j)) (P_m j)| ≤ 4 * K0 n E_lo (u j) ∧
            |K0 n E_lo (u j) * chordLen (P_m j).toSet (((spinePos18 x u j.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.1).2 : ℝ) / (n : ℝ)) (primVec (u j))| ≤ 4 * K0 n E_lo (u j) ∧
            |lineCardAt hn (spinePos18 x u j.1) (primVec (u j)) (P_m j) -
              K0 n E_lo (u j) * chordLen (P_m j).toSet (((spinePos18 x u j.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.1).2 : ℝ) / (n : ℝ)) (primVec (u j))| ≤ 3 := fun j => by
          have hB := hVInBox j
          let vp : Fin n × Fin n := (⟨(spinePos18 x u j.1).1.toNat, by omega⟩, ⟨(spinePos18 x u j.1).2.toNat, by omega⟩)
          have hv1 : ((vp.1.1 : ℝ)) = ((spinePos18 x u j.1).1 : ℝ) := by
            have : (vp.1.1 : ℤ) = (spinePos18 x u j.1).1 := Int.toNat_of_nonneg hB.1; exact_mod_cast this
          have hv2 : ((vp.2.1 : ℝ)) = ((spinePos18 x u j.1).2 : ℝ) := by
            have : (vp.2.1 : ℤ) = (spinePos18 x u j.1).2 := Int.toNat_of_nonneg hB.2.2.1; exact_mod_cast this
          have hLC : lineCardAt hn (spinePos18 x u j.1) (primVec (u j)) (P_m j) =
              ((scLinePtsDir vp (primVec (u j)) (scLatticeCellPts n (P_m j).toSet)).card : ℝ) := by
            unfold lineCardAt; rw [dif_pos hB]
          refine ⟨?_, ?_, ?_⟩
          · rw [hLC, abs_of_nonneg (Nat.cast_nonneg _)]
            exact scLinePtsDir_card_le_four_K0 hn vp (huPi j) (hEloU j).2 (hEloU j).1 (P_m j)
          · have hK0 := K0_nonneg n E_lo (u j)
            have hC0 := chordLen_nonneg (P_m j).toSet (((spinePos18 x u j.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.1).2 : ℝ) / (n : ℝ)) (primVec (u j))
            have hC1 := chordLen_le_one (P_m j).measurableSet (((spinePos18 x u j.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.1).2 : ℝ) / (n : ℝ)) (primVec (u j))
            rw [abs_of_nonneg (mul_nonneg hK0 hC0)]; nlinarith
          · rw [hLC, ← hv1, ← hv2]
            exact scLinePtsDir_card_sub_K0_chordLen_le_three hn vp (huPi j) (hEloU j).2 (hEloU j).1 (P_m j)
        have hTel := abs_prod_sub_prod_le_real
          (fun j => lineCardAt hn (spinePos18 x u j.1) (primVec (u j)) (P_m j))
          (fun j => K0 n E_lo (u j) * chordLen (P_m j).toSet (((spinePos18 x u j.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.1).2 : ℝ) / (n : ℝ)) (primVec (u j)))
          (fun j => 4 * K0 n E_lo (u j))
          (fun j => mul_nonneg (by norm_num) (K0_nonneg _ _ _))
          (fun j => (hEach j).1) (fun j => (hEach j).2.1)
        calc _ ≤ ∑ k : Fin 18, 3 * ∏ j ∈ Finset.univ.erase k, (4 * K0 n E_lo (u j)) :=
              le_trans hTel (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hEach k).2.2
                (Finset.prod_nonneg fun _ _ => mul_nonneg (by norm_num) (K0_nonneg _ _ _)))
          _ = 3 * (4 : ℝ) ^ 17 * ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_univ, Fintype.card_fin]; ring
      · push Not at hMemV; rcases hMemV with ⟨j₀, hj₀⟩
        have hP0 : ∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
            ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by unfold scInd; exact if_neg hj₀)
        rw [hP0, zero_mul, zero_mul, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
    · rw [if_neg hEloU]
      push Not at hEloU; rcases hEloU with ⟨j₀, hj₀⟩
      have hK0Zero : K0 n E_lo (u j₀) = 0 := by
        unfold K0; exact if_neg fun ⟨h1, h2, _⟩ => h2 (hj₀ h1)
      have hP0 : ∏ j : Fin 18, K0 n E_lo (u j) *
          chordLen (P_m j).toSet (((spinePos18 x u j.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.1).2 : ℝ) / (n : ℝ)) (primVec (u j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hK0Zero, zero_mul])
      rw [hP0, mul_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
  have hBox4n : ((openBox n).card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := openBox_card_le_four_sq hn
  have hEachK : ∀ k : Fin 18, ∑ u ∈ U18 n w, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) ≤
      (C_all * B ^ 16 / ((n : ℝ) ^ 2)) * (12 * B) * (4 * (n : ℝ) ^ 2) := fun k => by
    have hC1 := sum_U18_replace_one_step_le hn E_lo w k (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hB8
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hC1
    have hEq1 : 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) = 12 * B := by dsimp [B]; ring
    rw [hEq1] at hC1; exact le_trans hC1 (mul_le_mul_of_nonneg_left hBox4n (by positivity))
  calc _ ≤ ∑ u ∈ U18 n w, (3 * (4 : ℝ) ^ 17 * ∑ k : Fin 18, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j)) :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hPerU)
    _ = 3 * (4 : ℝ) ^ 17 * ∑ k : Fin 18, ∑ u ∈ U18 n w, ∏ j ∈ Finset.univ.erase k, K0 n E_lo (u j) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 3 * (4 : ℝ) ^ 17 * ∑ _k : Fin 18, ((C_all * B ^ 16 / ((n : ℝ) ^ 2)) * (12 * B) * (4 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hEachK k) (by positivity)
    _ = C_all * T18 * (18 * 3 * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) := by
        simp [Finset.sum_const]; dsimp [T18, B]; field_simp [hnPos.ne', h1LogPos.ne']; try ring

/-- **Step 3E-3 (`abs_p18Chord_sub_goodPlus_le`)**:
    Bounds `|p18Chord - p18GoodPlus|` via 17 bad-angle removals (`(C1)` + `sum_K0_badAngle_le`)
    and 17 vertex-collar smoothings (`(C2)` `sum_U18_vertex_collar_le`)! -/
lemma abs_p18Chord_sub_goodPlus_le {n : ℕ} (hn : 1 ≤ n) {E_lo ε_bad η L_len L_inv : ℝ}
    (hElo : 1 ≤ E_lo) (hε : 0 < ε_bad) (hη : 0 < η) (hLlen : 0 ≤ L_len) (hLinv : 0 ≤ L_inv)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly)
    (hLenV : ∀ j : Fin 17, ((P_v j).allStrips.length : ℝ) ≤ L_len)
    (hInvV : ∀ j : Fin 17, (P_v j).invNormSum ≤ L_inv)
    (hLenM : ∀ j : Fin 18, ((P_m j).allStrips.length : ℝ) ≤ L_len)
    (x z : Fin n × Fin n)
    {C_all : ℝ} (hCall : 0 ≤ C_all)
    (hB4 : ∀ z' : ℤ × ℤ, realConvK0 n E_lo 4 z' ≤ C_all * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 8 / ((n : ℝ) ^ 2))
    (hB5 : ∀ z' : ℤ × ℤ, realConvK0 n E_lo 5 z' ≤ C_all * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 10 / ((n : ℝ) ^ 2))
    (hB8 : ∀ z' : ℤ × ℤ, realConvK0 n E_lo 8 z' ≤ C_all * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 16 / ((n : ℝ) ^ 2)) :
    let B : ℝ := (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))
    let T18 : ℝ := B ^ 18 / ((n : ℝ) ^ 2)
    |p18Chord E_lo P_v P_m x z - p18GoodPlus E_lo ε_bad η P_v P_m x z| ≤
      C_all * T18 *
        (17 * 12 * L_len * (36 * ε_bad + 16 / (E_lo * (1 + Real.log (n : ℝ)))) +
         17 * (12 : ℝ) ^ 9 * (72 * L_len * ε_bad + 48 * η * L_inv / ε_bad +
           L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ)))) := by
  intro B T18
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have h1LogPos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hEloPos : 0 < E_lo := by linarith
  set w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
  -- Intermediate sum `p18Mid`: applies `¬ IsBadAngle` mask to steps `1..17` while keeping exact `scInd` at vertices!
  let midTerm : (Fin 18 → ℤ × ℤ) → ℝ := fun u =>
    (K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))) *
    ∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
      (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (primVec (u ⟨j₀.1 + 1, by omega⟩)) then 0
       else scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ),
                    ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
            chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet
              (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))
              (primVec (u ⟨j₀.1 + 1, by omega⟩)))
  set P_mid : ℝ := ∑ u ∈ U18 n w, midTerm u
  -- Rewrite `p18Chord` in `(u 0) * ∏_{j₀ : Fin 17}` form:
  have hChordEq : p18Chord E_lo P_v P_m x z =
      ∑ u ∈ U18 n w,
        (K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))) *
        ∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
          (scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ),
                   ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
           chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet
             (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))
             (primVec (u ⟨j₀.1 + 1, by omega⟩))) := by
    unfold p18Chord; dsimp only
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Fin.prod_univ_succ (f := fun j : Fin 18 => K0 n E_lo (u j) *
      chordLen (P_m j).toSet (((spinePos18 x u j.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.1).2 : ℝ) / (n : ℝ)) (primVec (u j)))]
    have hV0 := (spinePos18_zero_and_18 x z hu).1
    have hX0 : (((spinePos18 x u 0).1 : ℝ) / (n : ℝ), ((spinePos18 x u 0).2 : ℝ) / (n : ℝ)) =
        ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) := by rw [hV0]; rfl
    rw [Fin.val_zero, hX0]
    have hTail : (∏ j : Fin 17, scInd ((((spinePos18 x u (j.1 + 1)).1 : ℝ) / (n : ℝ),
            ((spinePos18 x u (j.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j).toSet)) *
        (∏ j : Fin 17, K0 n E_lo (u j.succ) *
          chordLen (P_m j.succ).toSet (((spinePos18 x u j.succ.1).1 : ℝ) / (n : ℝ), ((spinePos18 x u j.succ.1).2 : ℝ) / (n : ℝ)) (primVec (u j.succ))) =
        ∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
          (scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ),
                   ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
           chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet
             (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))
             (primVec (u ⟨j₀.1 + 1, by omega⟩))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j₀ _ => by
        have hS : j₀.succ = ⟨j₀.1 + 1, by omega⟩ := rfl
        rw [hS]; dsimp only; ring
    rw [← mul_assoc, mul_comm (∏ j : Fin 17, scInd _), mul_assoc, hTail]
  -- (A) `|p18Chord - P_mid| ≤ 17 * 12 * L_len * ...`:
  have hPartA : |p18Chord E_lo P_v P_m x z - P_mid| ≤
      C_all * T18 * (17 * 12 * L_len * (36 * ε_bad + 16 / (E_lo * (1 + Real.log (n : ℝ))))) := by
    rw [hChordEq]; dsimp only [P_mid, midTerm]; rw [← Finset.sum_sub_distrib]
    have hPerU : ∀ u ∈ U18 n w,
        |(K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))) *
          (∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            (scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
             chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩)))) -
         (K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))) *
          (∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (primVec (u ⟨j₀.1 + 1, by omega⟩)) then 0
             else scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
                  chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩))))| ≤
        ∑ j₀ : Fin 17, (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (u ⟨j₀.1 + 1, by omega⟩) then K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) else 0) *
          ∏ j ∈ Finset.univ.erase (⟨j₀.1 + 1, by omega⟩ : Fin 18), K0 n E_lo (u j) := fun u _ => by
      rw [← mul_sub, abs_mul]
      have h0Le : |K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))| ≤ K0 n E_lo (u 0) := by
        rw [abs_of_nonneg (mul_nonneg (K0_nonneg _ _ _) (chordLen_nonneg _ _ _))]
        exact mul_le_of_le_one_right (K0_nonneg _ _ _) (chordLen_le_one (P_m 0).measurableSet _ _)
      have hTel := abs_prod_sub_prod_le_real
        (fun j₀ : Fin 17 => K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
          (scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
           chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩))))
        (fun j₀ : Fin 17 => K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
          (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (primVec (u ⟨j₀.1 + 1, by omega⟩)) then 0
           else scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
                chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩))))
        (fun j₀ : Fin 17 => K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩))
        (fun _ => K0_nonneg _ _ _)
        (fun j₀ => by
          let pt := (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))
          let ev := primVec (u ⟨j₀.1 + 1, by omega⟩)
          have hI := scInd_bounds' (pt ∈ (P_v j₀).toSet)
          have hC0 := chordLen_nonneg (P_m ⟨j₀.1 + 1, by omega⟩).toSet pt ev
          have hC1 := chordLen_le_one (P_m ⟨j₀.1 + 1, by omega⟩).measurableSet pt ev
          rw [abs_of_nonneg (mul_nonneg (K0_nonneg _ _ _) (mul_nonneg hI.1 hC0))]
          exact mul_le_of_le_one_right (K0_nonneg _ _ _) (by nlinarith))
        (fun j₀ => by
          split_ifs
          · rw [mul_zero, abs_zero]; exact K0_nonneg _ _ _
          · let pt := (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))
            let ev := primVec (u ⟨j₀.1 + 1, by omega⟩)
            have hI := scInd_bounds' (pt ∈ (P_v j₀).toSet)
            have hC0 := chordLen_nonneg (P_m ⟨j₀.1 + 1, by omega⟩).toSet pt ev
            have hC1 := chordLen_le_one (P_m ⟨j₀.1 + 1, by omega⟩).measurableSet pt ev
            rw [abs_of_nonneg (mul_nonneg (K0_nonneg _ _ _) (mul_nonneg hI.1 hC0))]
            exact mul_le_of_le_one_right (K0_nonneg _ _ _) (by nlinarith))
      have hStepDiff : ∀ j₀ : Fin 17,
          |K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            (scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
             chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩))) -
           K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (primVec (u ⟨j₀.1 + 1, by omega⟩)) then 0
             else scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
                  chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩)))| ≤
          if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (u ⟨j₀.1 + 1, by omega⟩) then K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) else 0 := fun j₀ => by
        by_cases hu0 : u ⟨j₀.1 + 1, by omega⟩ = (0, 0)
        · have hK0 : K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) = 0 := by unfold K0; simp [hu0]
          rw [hK0]; simp
        · have hIff := isBadAngle_primVec_iff (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad hu0
          split_ifs with h1 h2
          · rw [mul_zero, sub_zero]
            let pt := (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))
            let ev := primVec (u ⟨j₀.1 + 1, by omega⟩)
            have hI := scInd_bounds' (pt ∈ (P_v j₀).toSet)
            have hC0 := chordLen_nonneg (P_m ⟨j₀.1 + 1, by omega⟩).toSet pt ev
            have hC1 := chordLen_le_one (P_m ⟨j₀.1 + 1, by omega⟩).measurableSet pt ev
            rw [abs_of_nonneg (mul_nonneg (K0_nonneg _ _ _) (mul_nonneg hI.1 hC0))]
            exact mul_le_of_le_one_right (K0_nonneg _ _ _) (by nlinarith)
          · exact absurd (hIff.mp h1) h2
          · rw [sub_self, abs_zero]; exact K0_nonneg _ _ _
          · rw [sub_self, abs_zero]
      have hProdErase : ∀ j₀ : Fin 17,
          K0 n E_lo (u 0) * (∏ i ∈ (Finset.univ : Finset (Fin 17)).erase j₀, K0 n E_lo (u ⟨i.1 + 1, by omega⟩)) =
          ∏ j ∈ Finset.univ.erase (⟨j₀.1 + 1, by omega⟩ : Fin 18), K0 n E_lo (u j) := fun j₀ => by
        have h0Mem : (0 : Fin 18) ∈ Finset.univ.erase (⟨j₀.1 + 1, by omega⟩ : Fin 18) :=
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ (fun j => K0 n E_lo (u j)) h0Mem]
        congr 1
        refine Finset.prod_bij (fun i _ => ⟨i.1 + 1, by omega⟩)
          (fun i hi => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)), Finset.mem_univ _⟩⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => by
            have h1 := Finset.mem_erase.mp hj; have h2 := Finset.mem_erase.mp h1.2
            have hj0 : j.1 ≠ 0 := fun h => h1.1 (Fin.ext h)
            have hjLt := j.2
            refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => h2.1 (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)), Finset.mem_univ _⟩,
              Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      calc _ ≤ K0 n E_lo (u 0) * ∑ j₀ : Fin 17,
              (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (u ⟨j₀.1 + 1, by omega⟩) then K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) else 0) *
                ∏ i ∈ (Finset.univ : Finset (Fin 17)).erase j₀, K0 n E_lo (u ⟨i.1 + 1, by omega⟩) :=
            mul_le_mul h0Le (le_trans hTel (Finset.sum_le_sum fun j₀ _ => mul_le_mul_of_nonneg_right (hStepDiff j₀) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)))
              (abs_nonneg _) (K0_nonneg _ _ _)
        _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₀ _ => ?_
            rw [← hProdErase j₀]; ring
    calc _ ≤ ∑ u ∈ U18 n w, ∑ j₀ : Fin 17,
              (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (u ⟨j₀.1 + 1, by omega⟩) then K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) else 0) *
                ∏ j ∈ Finset.univ.erase (⟨j₀.1 + 1, by omega⟩ : Fin 18), K0 n E_lo (u j) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hPerU)
      _ = ∑ j₀ : Fin 17, ∑ u ∈ U18 n w,
            (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (u ⟨j₀.1 + 1, by omega⟩) then K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) else 0) *
              ∏ j ∈ Finset.univ.erase (⟨j₀.1 + 1, by omega⟩ : Fin 18), K0 n E_lo (u j) := Finset.sum_comm
      _ ≤ ∑ j₀ : Fin 17, (C_all * B ^ 16 / ((n : ℝ) ^ 2)) * (12 * B) *
            (L_len * (n : ℝ) ^ 2 * (36 * ε_bad * (1 + Real.log (n : ℝ)) + 16 / E_lo)) :=
          Finset.sum_le_sum fun j₀ _ => by
            have hC1 := sum_U18_replace_one_step_le hn E_lo w ⟨j₀.1 + 1, by omega⟩
              (fun v => if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad v then K0 n E_lo v else 0)
              (fun v => by split_ifs; exact K0_nonneg _ _ _; exact le_rfl) hB8
            have hBad := le_trans (sum_K0_badAngle_le (P_m ⟨j₀.1 + 1, by omega⟩) hε hElo hn)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hLenM ⟨j₀.1 + 1, by omega⟩) (sq_nonneg _)) (by positivity))
            have hEq1 : 12 * (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) = 12 * B := by dsimp [B]; ring
            rw [hEq1] at hC1
            exact le_trans hC1 (mul_le_mul_of_nonneg_left hBad (by positivity))
      _ = C_all * T18 * (17 * 12 * L_len * (36 * ε_bad + 16 / (E_lo * (1 + Real.log (n : ℝ))))) := by
          simp [Finset.sum_const]; dsimp [T18, B]; field_simp [hnPos.ne', hEloPos.ne', h1LogPos.ne']; try ring
  -- (B) `|P_mid - p18GoodPlus| ≤ 17 * 12^9 * ...` via 17 calls to `(C2)` `sum_U18_vertex_collar_le`!
  have hPartB : |P_mid - p18GoodPlus E_lo ε_bad η P_v P_m x z| ≤
      C_all * T18 * (17 * (12 : ℝ) ^ 9 * (72 * L_len * ε_bad + 48 * η * L_inv / ε_bad +
        L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ)))) := by
    dsimp only [P_mid, midTerm]; unfold p18GoodPlus; dsimp only
    rw [← Finset.sum_sub_distrib]
    have hPerU : ∀ u ∈ U18 n w,
        |(K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))) *
          (∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (primVec (u ⟨j₀.1 + 1, by omega⟩)) then 0
             else scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
                  chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩)))) -
         (K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))) *
          (∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))
              (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)))| ≤
        ∑ j₀ : Fin 17,
          (polyBumpPlus (P_v j₀) η (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) -
            scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet)) *
          ∏ j : Fin 18, K0 n E_lo (u j) := fun u _ => by
      rw [← mul_sub, abs_mul]
      have h0Le : |K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))| ≤ K0 n E_lo (u 0) := by
        rw [abs_of_nonneg (mul_nonneg (K0_nonneg _ _ _) (chordLen_nonneg _ _ _))]
        exact mul_le_of_le_one_right (K0_nonneg _ _ _) (chordLen_le_one (P_m 0).measurableSet _ _)
      have hTel := abs_prod_sub_prod_le_real
        (fun j₀ : Fin 17 => K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
          (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (primVec (u ⟨j₀.1 + 1, by omega⟩)) then 0
           else scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
                chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩))))
        (fun j₀ : Fin 17 => K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
          p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))
            (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)))
        (fun j₀ : Fin 17 => K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩))
        (fun _ => K0_nonneg _ _ _)
        (fun j₀ => by
          split_ifs
          · rw [mul_zero, abs_zero]; exact K0_nonneg _ _ _
          · let pt := (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))
            let ev := primVec (u ⟨j₀.1 + 1, by omega⟩)
            have hI := scInd_bounds' (pt ∈ (P_v j₀).toSet)
            have hC0 := chordLen_nonneg (P_m ⟨j₀.1 + 1, by omega⟩).toSet pt ev
            have hC1 := chordLen_le_one (P_m ⟨j₀.1 + 1, by omega⟩).measurableSet pt ev
            rw [abs_of_nonneg (mul_nonneg (K0_nonneg _ _ _) (mul_nonneg hI.1 hC0))]
            exact mul_le_of_le_one_right (K0_nonneg _ _ _) (by nlinarith))
        (fun j₀ => by
          have hB := p18StepFun_bounds P_v P_m (ε_bad := ε_bad) hη j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))
            (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))
          rw [abs_of_nonneg (mul_nonneg (K0_nonneg _ _ _) hB.1)]
          exact mul_le_of_le_one_right (K0_nonneg _ _ _) hB.2)
      have hStepDiff : ∀ j₀ : Fin 17,
          |K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            (if IsBadAngle (P_m ⟨j₀.1 + 1, by omega⟩) ε_bad (primVec (u ⟨j₀.1 + 1, by omega⟩)) then 0
             else scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) *
                  chordLen (P_m ⟨j₀.1 + 1, by omega⟩).toSet (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩))) -
           K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))
              (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))| ≤
          K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            (polyBumpPlus (P_v j₀) η (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) -
              scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet)) := fun j₀ => by
        have hS := polyBump_sandwich (P_v j₀) hη (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ))
        have hD0 : 0 ≤ polyBumpPlus (P_v j₀) η (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) -
            scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet) :=
          sub_nonneg.mpr hS.2.2.1
        unfold p18StepFun; split_ifs
        · rw [sub_self, abs_zero]; exact mul_nonneg (K0_nonneg _ _ _) hD0
        · rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (K0_nonneg _ _ _),
              abs_of_nonneg (chordLen_nonneg _ _ _), abs_sub_comm, abs_of_nonneg hD0]
          have hC1 := chordLen_le_one (P_m ⟨j₀.1 + 1, by omega⟩).measurableSet
            (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) (primVec (u ⟨j₀.1 + 1, by omega⟩))
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hD0 hC1) (K0_nonneg _ _ _)
      have hProdAll : ∀ j₀ : Fin 17,
          K0 n E_lo (u 0) * (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            ∏ i ∈ (Finset.univ : Finset (Fin 17)).erase j₀, K0 n E_lo (u ⟨i.1 + 1, by omega⟩)) =
          ∏ j : Fin 18, K0 n E_lo (u j) := fun j₀ => by
        rw [Fin.prod_univ_succ (f := fun j : Fin 18 => K0 n E_lo (u j))]; congr 1
        rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin 17)) (fun i : Fin 17 => K0 n E_lo (u i.succ)) (Finset.mem_univ j₀)]
        rfl
      calc _ ≤ K0 n E_lo (u 0) * ∑ j₀ : Fin 17,
              (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
                (polyBumpPlus (P_v j₀) η (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) -
                  scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet))) *
                ∏ i ∈ (Finset.univ : Finset (Fin 17)).erase j₀, K0 n E_lo (u ⟨i.1 + 1, by omega⟩) :=
            mul_le_mul h0Le (le_trans hTel (Finset.sum_le_sum fun j₀ _ => mul_le_mul_of_nonneg_right (hStepDiff j₀) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)))
              (abs_nonneg _) (K0_nonneg _ _ _)
        _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₀ _ => ?_
            rw [← hProdAll j₀]; ring
    calc _ ≤ ∑ u ∈ U18 n w, ∑ j₀ : Fin 17,
              (polyBumpPlus (P_v j₀) η (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) -
                scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet)) *
              ∏ j : Fin 18, K0 n E_lo (u j) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hPerU)
      _ = ∑ j₀ : Fin 17, ∑ u ∈ U18 n w,
            (polyBumpPlus (P_v j₀) η (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) -
              scInd ((((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) ∈ (P_v j₀).toSet)) *
            ∏ j : Fin 18, K0 n E_lo (u j) := Finset.sum_comm
      _ ≤ ∑ _j₀ : Fin 17, (12 : ℝ) ^ 9 * C_all * B ^ 17 / ((n : ℝ) ^ 2) *
            ((n : ℝ) ^ 2 * ((72 * L_len * ε_bad + 48 * η * L_inv / ε_bad) * (1 + Real.log (n : ℝ)) +
              L_len * (32 / E_lo + 24))) :=
          Finset.sum_le_sum fun j₀ _ => by
            have hC2 := sum_U18_vertex_collar_le hn hη hε hElo x z j₀ (P_v j₀) hCall hB4 hB5
            dsimp only at hC2
            have hGLe : (n : ℝ) ^ 2 * ((72 * ((P_v j₀).allStrips.length : ℝ) * ε_bad + 48 * η * (P_v j₀).invNormSum / ε_bad) * (1 + Real.log (n : ℝ)) +
                ((P_v j₀).allStrips.length : ℝ) * (32 / E_lo + 24)) ≤
                (n : ℝ) ^ 2 * ((72 * L_len * ε_bad + 48 * η * L_inv / ε_bad) * (1 + Real.log (n : ℝ)) +
                L_len * (32 / E_lo + 24)) := by
              refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) h1LogPos.le) ?_) (sq_nonneg _)
              · have := hLenV j₀; nlinarith
              · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hInvV j₀) (by positivity)) hε.le
              · exact mul_le_mul_of_nonneg_right (hLenV j₀) (by positivity)
            exact le_trans hC2 (mul_le_mul_of_nonneg_left hGLe (by positivity))
      _ = C_all * T18 * (17 * (12 : ℝ) ^ 9 * (72 * L_len * ε_bad + 48 * η * L_inv / ε_bad +
            L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ)))) := by
          simp [Finset.sum_const]; dsimp [T18, B]; field_simp [hnPos.ne', hε.ne', hEloPos.ne', h1LogPos.ne']; try ring
  have hTri := abs_add_le (p18Chord E_lo P_v P_m x z - P_mid) (P_mid - p18GoodPlus E_lo ε_bad η P_v P_m x z)
  rw [sub_add_sub_cancel] at hTri
  linarith [hTri, hPartA, hPartB]

private lemma tent2DTrigEval_periodize40_p18StepFun_approx {n M K : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M) (hK : 1 ≤ K)
    {ε_bad η L_norm : ℝ} (hε : 0 < ε_bad) (hη : 0 < η) (hLnorm : 0 ≤ L_norm)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly)
    (j₀ : Fin 17) (hNormJ : (P_v j₀).normalSum ≤ L_norm) (e : ℤ × ℤ)
    {v : ℤ × ℤ} (hv1 : v.1.natAbs ≤ 19 * n) (hv2 : v.2.natAbs ≤ 19 * n)
    (hDeltaLe1 : (40 * (2 * L_norm / η + 4 / ε_bad) + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ) ≤ 1) :
    ‖(p18StepFun P_v P_m ε_bad η j₀ e ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) : ℂ)‖ ≤ 2 ∧
    ‖tent2DTrigEval M K (periodize40 (p18StepFun P_v P_m ε_bad η j₀ e))
        ((v.1 : ℝ) / (40 * (n : ℝ)), (v.2 : ℝ) / (40 * (n : ℝ)))‖ ≤ 2 ∧
    ‖(p18StepFun P_v P_m ε_bad η j₀ e ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) : ℂ) -
      tent2DTrigEval M K (periodize40 (p18StepFun P_v P_m ε_bad η j₀ e))
        ((v.1 : ℝ) / (40 * (n : ℝ)), (v.2 : ℝ) / (40 * (n : ℝ)))‖ ≤
      (40 * (2 * L_norm / η + 4 / ε_bad) + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ) := by
  set L_F : ℝ := 2 * L_norm / η + 4 / ε_bad
  have hLF0 : 0 ≤ L_F := by dsimp [L_F]; positivity
  set Fj := p18StepFun P_v P_m ε_bad η j₀ e
  have hF1 : ∀ q, |Fj q| ≤ 1 := fun q => by
    dsimp only [Fj]
    have hB := p18StepFun_bounds P_v P_m (ε_bad := ε_bad) hη j₀ e q
    rw [abs_of_nonneg hB.1]; exact hB.2
  have hFLip : ∀ p q, |Fj p - Fj q| ≤ L_F * max |p.1 - q.1| |p.2 - q.2| := fun p q => by
    dsimp only [Fj]
    have h1 := p18StepFun_lip P_v P_m hε hη j₀ e p q
    have h2 : 2 * (P_v j₀).normalSum / η + 4 / ε_bad ≤ L_F := by
      dsimp [L_F]; linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNormJ zero_le_two) hη.le]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_trans (abs_nonneg _) (le_max_left _ _)))
  have hApprox := (tent2DTrigPoly_approx hM hK (periodize40 Fj) (40 * L_F + 80) (by positivity)
    (abs_periodize40_le_one hF1) (periodize40_lip_distToInt hLF0 hF1 hFLip)).2
    ((v.1 : ℝ) / (40 * (n : ℝ))) ((v.2 : ℝ) / (40 * (n : ℝ)))
  have hPerEq : periodize40 Fj ((v.1 : ℝ) / (40 * (n : ℝ)), (v.2 : ℝ) / (40 * (n : ℝ))) =
      Fj ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) := periodize40_eq_of_box19 Fj hn hv1 hv2
  rw [hPerEq] at hApprox
  have hErr : ‖(Fj ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) : ℂ) -
      tent2DTrigEval M K (periodize40 Fj) ((v.1 : ℝ) / (40 * (n : ℝ)), (v.2 : ℝ) / (40 * (n : ℝ)))‖ ≤
      (40 * L_F + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ) := hApprox
  have hN1 : ‖(Fj ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hF1 _
  have hN2 : ‖tent2DTrigEval M K (periodize40 Fj) ((v.1 : ℝ) / (40 * (n : ℝ)), (v.2 : ℝ) / (40 * (n : ℝ)))‖ ≤ 2 := by
    have hT := norm_sub_norm_le (tent2DTrigEval M K (periodize40 Fj) ((v.1 : ℝ) / (40 * (n : ℝ)), (v.2 : ℝ) / (40 * (n : ℝ))))
      (Fj ((v.1 : ℝ) / (n : ℝ), (v.2 : ℝ) / (n : ℝ)) : ℂ)
    rw [norm_sub_rev] at hT
    have hD1 : (40 * L_F + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ) ≤ 1 := hDeltaLe1
    linarith
  exact ⟨by linarith, hN2, hErr⟩

set_option maxHeartbeats 600000 in
/-- **Step 3E-4 (`norm_p18GoodPlus_sub_p18Sm_le`)**:
    Approximates `periodize40 (p18StepFun ...)` by `tent2DTrigEval M K` at `N = 40 * n`,
    bounding `‖(p18GoodPlus : ℂ) - p18Sm‖ ≤ 17 * 2^16 * δ_trig * C_9 * T_{18}`! -/
lemma norm_p18GoodPlus_sub_p18Sm_le {n M K : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M) (hK : 1 ≤ K)
    {E_lo ε_bad η L_norm : ℝ} (hε : 0 < ε_bad) (hη : 0 < η) (hLnorm : 0 ≤ L_norm)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly)
    (hNormV : ∀ j : Fin 17, (P_v j).normalSum ≤ L_norm)
    (x z : Fin n × Fin n)
    {C₉ : ℝ} (hB9 : ∀ z' : ℤ × ℤ, realConvK0 n E_lo 9 z' ≤ C₉ * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2))
    (hDeltaLe1 : (40 * (2 * L_norm / η + 4 / ε_bad) + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ) ≤ 1) :
    let B : ℝ := (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))
    let T18 : ℝ := B ^ 18 / ((n : ℝ) ^ 2)
    let δ_trig : ℝ := (40 * (2 * L_norm / η + 4 / ε_bad) + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ)
    ‖(p18GoodPlus E_lo ε_bad η P_v P_m x z : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x z‖ ≤
      17 * (2 : ℝ) ^ 16 * δ_trig * (C₉ * T18) := by
  intro B T18 δ_trig
  set w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
  have hδ0 : 0 ≤ δ_trig := by dsimp [δ_trig]; positivity
  unfold p18GoodPlus p18Sm; dsimp only
  rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  have hPerU : ∀ u ∈ U18 n w,
      ‖((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) *
          ∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))
              (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) : ℝ) : ℂ) -
       ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ) *
        ∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ) *
          tent2DTrigEval M K (periodize40 (p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))))
            (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (40 * (n : ℝ)), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (40 * (n : ℝ)))‖ ≤
      17 * (2 : ℝ) ^ 16 * δ_trig * ∏ j : Fin 18, K0 n E_lo (u j) := fun u hu => by
    let aFun : Fin 17 → ℂ := fun j₀ =>
      (p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))
        (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) : ℂ)
    let bFun : Fin 17 → ℂ := fun j₀ =>
      tent2DTrigEval M K (periodize40 (p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))))
        (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (40 * (n : ℝ)), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (40 * (n : ℝ)))
    let prefC : ℂ :=
      ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ) *
      ∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ)
    have hLhsEq : ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) *
          ∏ j₀ : Fin 17, K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))
              (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
        prefC * ∏ j₀ : Fin 17, aFun j₀ := by
      rw [Complex.ofReal_mul, Complex.ofReal_prod]
      have hP : (∏ j₀ : Fin 17, ((K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) *
            p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))
              (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (n : ℝ), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
          (∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ)) * ∏ j₀ : Fin 17, aFun j₀ := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j₀ _ => Complex.ofReal_mul _ _
      rw [hP]; dsimp only [prefC]; ring
    have hRhsEq : ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ) *
          (∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ) *
            tent2DTrigEval M K (periodize40 (p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))))
              (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (40 * (n : ℝ)), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (40 * (n : ℝ)))) =
        prefC * ∏ j₀ : Fin 17, bFun j₀ := by
      rw [Finset.prod_mul_distrib]; dsimp only [prefC, bFun]; ring
    rw [hLhsEq, hRhsEq, ← mul_sub, norm_mul]
    have hPrefLe : ‖prefC‖ ≤ ∏ j : Fin 18, K0 n E_lo (u j) := by
      dsimp only [prefC]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
      have h0Le : |K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0))| ≤ K0 n E_lo (u 0) := by
        rw [abs_of_nonneg (mul_nonneg (K0_nonneg _ _ _) (chordLen_nonneg _ _ _))]
        exact mul_le_of_le_one_right (K0_nonneg _ _ _) (chordLen_le_one (P_m 0).measurableSet _ _)
      have hPEq : ∏ j₀ : Fin 17, ‖(K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ)‖ =
          ∏ j₀ : Fin 17, K0 n E_lo (u j₀.succ) :=
        Finset.prod_congr rfl fun j₀ _ => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K0_nonneg _ _ _)]; rfl
      rw [hPEq, Fin.prod_univ_succ (f := fun j : Fin 18 => K0 n E_lo (u j))]
      exact mul_le_mul_of_nonneg_right h0Le (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
    have hEachJ : ∀ j₀ : Fin 17, ‖aFun j₀‖ ≤ 2 ∧ ‖bFun j₀‖ ≤ 2 ∧ ‖aFun j₀ - bFun j₀‖ ≤ δ_trig := fun j₀ =>
      tent2DTrigEval_periodize40_p18StepFun_approx hn hM hK hε hη hLnorm P_v P_m j₀ (hNormV j₀)
        (primVec (u ⟨j₀.1 + 1, by omega⟩))
        (spinePos18_natAbs_le hn x hu (j₀.1 + 1)).1 (spinePos18_natAbs_le hn x hu (j₀.1 + 1)).2 hDeltaLe1
    have hProdDiff : ‖(∏ j₀ : Fin 17, aFun j₀) - (∏ j₀ : Fin 17, bFun j₀)‖ ≤ ((17 : ℕ) : ℝ) * (2 : ℝ) ^ (17 - 1) * δ_trig :=
      norm_prod_sub_prod_le_complex (m := 17) (by omega) aFun bFun zero_le_two hδ0
        (fun j₀ => (hEachJ j₀).1) (fun j₀ => (hEachJ j₀).2.1) (fun j₀ => (hEachJ j₀).2.2)
    have h17Eq : ((17 : ℕ) : ℝ) * (2 : ℝ) ^ (17 - 1) * δ_trig = 17 * (2 : ℝ) ^ 16 * δ_trig := by norm_num
    rw [h17Eq] at hProdDiff
    calc _ ≤ (∏ j : Fin 18, K0 n E_lo (u j)) * (17 * (2 : ℝ) ^ 16 * δ_trig) :=
          mul_le_mul hPrefLe hProdDiff (norm_nonneg _) (Finset.prod_nonneg fun _ _ => K0_nonneg _ _ _)
      _ = 17 * (2 : ℝ) ^ 16 * δ_trig * ∏ j : Fin 18, K0 n E_lo (u j) := by ring
  calc _ ≤ ∑ u ∈ U18 n w, (17 * (2 : ℝ) ^ 16 * δ_trig * ∏ j : Fin 18, K0 n E_lo (u j)) :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum hPerU)
    _ = 17 * (2 : ℝ) ^ 16 * δ_trig * ∑ u ∈ U18 n w, ∏ j : Fin 18, K0 n E_lo (u j) := (Finset.mul_sum _ _ _).symm
    _ ≤ 17 * (2 : ℝ) ^ 16 * δ_trig * (C₉ * T18) :=
        mul_le_mul_of_nonneg_left
          (sum_U18_K0_le n E_lo w (fun z' => by dsimp only [T18, B]; rw [← mul_div_assoc]; exact hB9 z'))
          (by positivity)

/-! ### Part 4: Section 4 — Exact `N = 40 * n` Torus Expansion & Master Export `exists_D0_path_arith_smooth_P18` -/

/-- Exact integer-cast identity for the 1D torus additive character `e1D`. -/
lemma e1D_of_int_cast {N : ℕ} [NeZero N] (a : ℤ) :
    e1D N (a : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (N : ℂ))) := by
  by_cases ha : 0 ≤ a
  · have hEq : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg ha).symm
    conv_lhs => rw [hEq, Int.cast_natCast]
    rw [e1D_of_nat_cast]; congr 2; rw [hEq]; push_cast; rfl
  · push Not at ha
    set m : ℕ := (-a).toNat
    have hEq : a = -(m : ℤ) := by have := Int.toNat_of_nonneg (show 0 ≤ -a by omega); omega
    conv_lhs => rw [hEq, Int.cast_neg, Int.cast_natCast]
    rw [e1D_neg, e1D_of_nat_cast, Complex.star_def, ← Complex.exp_conj]
    congr 1; rw [hEq]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      Int.cast_neg, Int.cast_natCast]
    ring

/-- Exact 2D torus character alignment: `chi2D N (toTorus N k) (toTorus N v) = exp(2πi (k₁ v₁/N + k₂ v₂/N))`. -/
lemma chi2D_toTorus_eq_exp {N : ℕ} [NeZero N] (k v : ℤ × ℤ) :
    chi2D N (toTorus N k) (toTorus N v) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((k.1 : ℂ) * (((v.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) + (k.2 : ℂ) * (((v.2 : ℝ) / (N : ℝ) : ℝ) : ℂ))) := by
  unfold chi2D toTorus; dsimp only
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, e1D_of_int_cast]
  congr 1; push_cast; ring

/-- Zero wrap-around for 18-step sums on `𝕋_{40 n}²` against any target `w ∈ openBox n`. -/
lemma toTorus40_sum_eq_iff {n : ℕ} (hn : 1 ≤ n) {u : Fin 18 → ℤ × ℤ}
    (hu : ∀ i, u i ∈ openBox n) {w : ℤ × ℤ} (hw : w ∈ openBox n) :
    toTorus (40 * n) (∑ i : Fin 18, (u i).1, ∑ i : Fin 18, (u i).2) = toTorus (40 * n) w ↔
      (∑ i : Fin 18, (u i).1) = w.1 ∧ (∑ i : Fin 18, (u i).2) = w.2 := by
  constructor
  · intro hEq
    have hBound : ∀ f : Fin 18 → ℤ, (∀ i, (f i).natAbs < n) → (∑ i : Fin 18, f i).natAbs < 20 * n := fun f hf => by
      have h1 : (∑ i : Fin 18, f i).natAbs ≤ ∑ i : Fin 18, (f i).natAbs := by
        induction (Finset.univ : Finset (Fin 18)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
      have h2 : ∑ i : Fin 18, (f i).natAbs ≤ ∑ _i : Fin 18, n := Finset.sum_le_sum fun i _ => (hf i).le
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
      omega
    have hSumB : (∑ i : Fin 18, (u i).1).natAbs < 2 * (10 * n) ∧ (∑ i : Fin 18, (u i).2).natAbs < 2 * (10 * n) :=
      ⟨by have := hBound (fun i => (u i).1) (fun i => (mem_openBox_iff.mp (hu i)).1); omega,
       by have := hBound (fun i => (u i).2) (fun i => (mem_openBox_iff.mp (hu i)).2); omega⟩
    have hWB : w.1.natAbs < 2 * (10 * n) ∧ w.2.natAbs < 2 * (10 * n) :=
      ⟨by have := (mem_openBox_iff.mp hw).1; omega, by have := (mem_openBox_iff.mp hw).2; omega⟩
    have hProd := toTorus_injOn_open2n (N := 40 * n) (n := 10 * n) (by omega) hSumB hWB hEq
    exact ⟨congrArg Prod.fst hProd, congrArg Prod.snd hProd⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- Exact DFT expansion of `embedTorusC N n (block2ModZ N n f g R S)` on `openBox n ×ˢ openBox n`. -/
lemma dft2D_embedTorusC_block2ModZ_eq {N n : ℕ} [NeZero N] (hN : 4 * n ≤ N)
    (f g : ℤ × ℤ → ℂ)
    (hg : ∀ w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → g w = 0)
    (R S ξ : ZMod N × ZMod N) :
    dft2D N (embedTorusC N n (block2ModZ N n f g R S)) ξ =
      ∑ p ∈ openBox n ×ˢ openBox n,
        (if det2 p.1 p.2 ≠ 0 then
          (f p.1 * chi2D N R (toTorus N p.1)) * (g p.2 * chi2D N S (toTorus N p.2))
        else 0) * chi2D N ξ (-(toTorus N (p.1.1 + p.2.1, p.1.2 + p.2.2))) := by
  -- First reduce `dft2D` of any `embedTorusC N n h` to `∑ w ∈ openBox (2 * n)`:
  have hEmbDft : ∀ h : ℤ × ℤ → ℂ, dft2D N (embedTorusC N n h) ξ =
      ∑ w ∈ openBox (2 * n), h w * chi2D N ξ (-(toTorus N w)) := fun h => by
    unfold dft2D
    let img := (openBox (2 * n)).image (toTorus N)
    have hZero : ∀ z : ZMod N × ZMod N, z ∉ img → embedTorusC N n h z = 0 := fun z hz => by
      unfold embedTorusC
      exact Finset.sum_eq_zero fun w hw => by
        have hNe : toTorus N w ≠ z := fun hEq => hz (Finset.mem_image.mpr ⟨w, hw, hEq⟩)
        simp [hNe]
    have hRes : ∑ z : ZMod N × ZMod N, embedTorusC N n h z * chi2D N ξ (-z) =
        ∑ z ∈ img, embedTorusC N n h z * chi2D N ξ (-z) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by rw [hZero z hz, zero_mul]
    rw [hRes, Finset.sum_image (fun u hu v hv hEq => toTorus_injOn_open2n hN (mem_openBox_iff.mp hu) (mem_openBox_iff.mp hv) hEq)]
    exact Finset.sum_congr rfl fun w hw => by rw [embedTorusC_toTorus hN h hw]
  rw [hEmbDft, Finset.sum_product]
  unfold block2ModZ
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haB := mem_openBox_iff.mp ha
  -- Reindex `w ∈ openBox (2 * n)` against `b ∈ openBox n` via `w = a + b`:
  have hSub : ∑ w ∈ openBox (2 * n),
        (if det2 a (w.1 - a.1, w.2 - a.2) ≠ 0 then
          (f a * chi2D N R (toTorus N a)) * (g (w.1 - a.1, w.2 - a.2) * chi2D N S (toTorus N (w.1 - a.1, w.2 - a.2)))
        else 0) * chi2D N ξ (-(toTorus N w)) =
      ∑ w ∈ (openBox n).image (fun b => (a.1 + b.1, a.2 + b.2)),
        (if det2 a (w.1 - a.1, w.2 - a.2) ≠ 0 then
          (f a * chi2D N R (toTorus N a)) * (g (w.1 - a.1, w.2 - a.2) * chi2D N S (toTorus N (w.1 - a.1, w.2 - a.2)))
        else 0) * chi2D N ξ (-(toTorus N w)) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro w hw; rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      have hbB := mem_openBox_iff.mp hb
      exact mem_openBox_iff.mpr ⟨by have := Int.natAbs_add_le a.1 b.1; omega, by have := Int.natAbs_add_le a.2 b.2; omega⟩
    · intro w _ hwNot
      have hbNot : ¬ ((w.1 - a.1).natAbs < n ∧ (w.2 - a.2).natAbs < n) := fun hB =>
        hwNot (Finset.mem_image.mpr ⟨(w.1 - a.1, w.2 - a.2), mem_openBox_iff.mpr hB, Prod.ext (by ring) (by ring)⟩)
      rw [hg _ hbNot]; simp
  rw [hSub, Finset.sum_image (fun b₁ _ b₂ _ hEq => Prod.ext
    (by have := congrArg Prod.fst hEq; dsimp at this; omega)
    (by have := congrArg Prod.snd hEq; dsimp at this; omega))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hSubB : (a.1 + b.1 - a.1, a.2 + b.2 - a.2) = b := Prod.ext (by ring) (by ring)
  rw [hSubB]

/-- **Exact 9-Block Fourier Inversion Identity on `U18 n w` at `N = 40 * n`**:
    Matches `((1/N²) ∑_ξ (∏_{m=0}^8 B̂_m(ξ)) χ_ξ(w))` IDENTICALLY with the modulated 18-step sum over `U18 n w`! -/
theorem sum_U18_mod_eq_fourier_inversion {n : ℕ} (hn : 1 ≤ n)
    (f g : Fin 9 → ℤ × ℤ → ℂ)
    (hg : ∀ m w, ¬ (w.1.natAbs < n ∧ w.2.natAbs < n) → g m w = 0)
    (R S : Fin 9 → ZMod (40 * n) × ZMod (40 * n))
    {w : ℤ × ℤ} (hw : w ∈ openBox n) :
    let N := 40 * n
    haveI : NeZero N := ⟨by omega⟩
    let B_hat := fun (m : Fin 9) (ξ : ZMod N × ZMod N) =>
      dft2D N (embedTorusC N n (block2ModZ N n (f m) (g m) (R m) (S m))) ξ
    ((1 : ℂ) / ((N : ℂ) ^ 2)) * ∑ ξ : ZMod N × ZMod N,
      (∏ m : Fin 9, B_hat m ξ) * chi2D N ξ (toTorus N w) =
    ∑ u ∈ U18 n w,
      ∏ m : Fin 9,
        (f m (u ⟨2 * m.1, by omega⟩) * chi2D N (R m) (toTorus N (u ⟨2 * m.1, by omega⟩))) *
        (g m (u ⟨2 * m.1 + 1, by omega⟩) * chi2D N (S m) (toTorus N (u ⟨2 * m.1 + 1, by omega⟩))) := by
  intro N B_hat
  haveI : NeZero N := ⟨by omega⟩
  have h4n : 4 * n ≤ N := by dsimp [N]; omega
  have hNne : ((N : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by dsimp [N]; omega))
  -- Expand each `B_hat m ξ` and apply `Finset.prod_univ_sum` over `P ∈ Fintype.piFinset`:
  let coeffP : Fin 9 → ((ℤ × ℤ) × (ℤ × ℤ)) → ℂ := fun m p =>
    if det2 p.1 p.2 ≠ 0 then
      (f m p.1 * chi2D N (R m) (toTorus N p.1)) * (g m p.2 * chi2D N (S m) (toTorus N p.2))
    else 0
  have hProdExp : ∀ ξ : ZMod N × ZMod N,
      (∏ m : Fin 9, B_hat m ξ) * chi2D N ξ (toTorus N w) =
      ∑ P ∈ Fintype.piFinset (fun _ : Fin 9 => openBox n ×ˢ openBox n),
        (∏ m : Fin 9, coeffP m (P m)) *
          chi2D N (toTorus N w - toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2))) ξ := fun ξ => by
    have hEach : ∀ m : Fin 9, B_hat m ξ =
        ∑ p ∈ openBox n ×ˢ openBox n, coeffP m p * chi2D N ξ (-(toTorus N (p.1.1 + p.2.1, p.1.2 + p.2.2))) := fun m =>
      dft2D_embedTorusC_block2ModZ_eq h4n (f m) (g m) (hg m) (R m) (S m) ξ
    simp_rw [hEach]
    rw [Finset.prod_univ_sum (t := fun _ : Fin 9 => openBox n ×ˢ openBox n)
      (f := fun m p => coeffP m p * chi2D N ξ (-(toTorus N (p.1.1 + p.2.1, p.1.2 + p.2.2))))]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
    congr 1
    have hChiProd : ∏ m : Fin 9, chi2D N ξ (-(toTorus N ((P m).1.1 + (P m).2.1, (P m).1.2 + (P m).2.2))) =
        chi2D N ξ (-(toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2)))) := by
      have hGen : ∀ s : Finset (Fin 9),
          ∏ m ∈ s, chi2D N ξ (-(toTorus N ((P m).1.1 + (P m).2.1, (P m).1.2 + (P m).2.2))) =
          chi2D N ξ (-(toTorus N (∑ m ∈ s, ((P m).1.1 + (P m).2.1), ∑ m ∈ s, ((P m).1.2 + (P m).2.2)))) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [toTorus, chi2D_zero_right]
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, Finset.sum_insert ha, ← chi2D_add_right]
          congr 1; unfold toTorus
          refine Prod.ext ?_ ?_ <;>
            simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add, Int.cast_add] <;> ring
      exact hGen Finset.univ
    rw [hChiProd, mul_comm, ← chi2D_sub_right, chi2D_comm]
  simp_rw [hProdExp]
  rw [Finset.sum_comm]
  have hOrth : ∀ P : Fin 9 → (ℤ × ℤ) × (ℤ × ℤ),
      ∑ ξ : ZMod N × ZMod N, (∏ m : Fin 9, coeffP m (P m)) *
        chi2D N (toTorus N w - toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2))) ξ =
      if toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2)) = toTorus N w then
        ((N : ℂ) ^ 2) * ∏ m : Fin 9, coeffP m (P m)
      else 0 := fun P => by
    rw [← Finset.mul_sum, sum_chi2D_orthog]
    by_cases hEq : toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2)) = toTorus N w
    · have hSub0 : toTorus N w - toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2)) = (0, 0) := by
        rw [hEq]; ext <;> simp
      rw [if_pos hSub0, if_pos hEq, mul_comm]
    · have hSubNe : toTorus N w - toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2)) ≠ (0, 0) :=
        fun h0 => hEq (sub_eq_zero.mp h0).symm
      rw [if_neg hSubNe, if_neg hEq, mul_zero]
  simp_rw [hOrth]
  rw [Finset.mul_sum]
  have hCancel : ∀ P : Fin 9 → (ℤ × ℤ) × (ℤ × ℤ),
      ((1 : ℂ) / ((N : ℂ) ^ 2)) *
        (if toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2)) = toTorus N w then
          ((N : ℂ) ^ 2) * ∏ m : Fin 9, coeffP m (P m) else 0) =
      if toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2)) = toTorus N w ∧
         (∀ m : Fin 9, det2 (P m).1 (P m).2 ≠ 0) then
        ∏ m : Fin 9, (f m (P m).1 * chi2D N (R m) (toTorus N (P m).1)) * (g m (P m).2 * chi2D N (S m) (toTorus N (P m).2))
      else 0 := fun P => by
    by_cases hEq : toTorus N (∑ m : Fin 9, ((P m).1.1 + (P m).2.1), ∑ m : Fin 9, ((P m).1.2 + (P m).2.2)) = toTorus N w
    · rw [if_pos hEq, one_div, inv_mul_cancel_left₀ hNne]
      by_cases hDet : ∀ m : Fin 9, det2 (P m).1 (P m).2 ≠ 0
      · rw [if_pos ⟨hEq, hDet⟩]; exact Finset.prod_congr rfl fun m _ => if_pos (hDet m)
      · rw [if_neg (fun h => hDet h.2)]
        push Not at hDet; rcases hDet with ⟨m₀, hm₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by dsimp [coeffP]; rw [if_neg (not_not.mpr hm₀)])
    · rw [if_neg hEq, mul_zero, if_neg (fun h => hEq h.1)]
  simp_rw [hCancel]
  rw [← Finset.sum_filter]
  -- Biject filtered `P` with `u ∈ U18 n w`:
  let toU : (Fin 9 → (ℤ × ℤ) × (ℤ × ℤ)) → (Fin 18 → ℤ × ℤ) := fun P i =>
    if i.1 % 2 = 0 then (P ⟨i.1 / 2, by omega⟩).1 else (P ⟨i.1 / 2, by omega⟩).2
  have hSumPair : ∀ (P : Fin 9 → (ℤ × ℤ) × (ℤ × ℤ)),
      (∑ i : Fin 18, (toU P i).1) = ∑ m : Fin 9, ((P m).1.1 + (P m).2.1) ∧
      (∑ i : Fin 18, (toU P i).2) = ∑ m : Fin 9, ((P m).1.2 + (P m).2.2) := fun P => by
    have hOne : ∀ (h : ℤ × ℤ → ℤ), ∑ i : Fin 18, h (toU P i) = ∑ m : Fin 9, (h (P m).1 + h (P m).2) := fun h => by
      let e : Fin 9 × Bool ≃ Fin 18 :=
        { toFun := fun ⟨m, b⟩ => if b then ⟨2 * m.1 + 1, by omega⟩ else ⟨2 * m.1, by omega⟩
          invFun := fun i => (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
          left_inv := fun ⟨m, b⟩ => by
            cases b
            · exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; simp [show (2 * m.1) % 2 ≠ 1 by omega])
            · exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; simp [show (2 * m.1 + 1) % 2 = 1 by omega])
          right_inv := fun i => by
            by_cases h1 : i.1 % 2 = 1
            · simp [h1]; ext; dsimp; omega
            · simp [h1]; ext; dsimp; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_bool, add_comm]
      have h0 : toU P (e (m, false)) = (P m).1 := by
        dsimp [e, toU]; rw [if_pos (by omega)]; congr 2; ext; dsimp; omega
      have h1 : toU P (e (m, true)) = (P m).2 := by
        dsimp [e, toU]; rw [if_neg (by omega)]; congr 2; ext; dsimp; omega
      rw [h0, h1]
    exact ⟨hOne Prod.fst, hOne Prod.snd⟩
  refine Finset.sum_bij (fun P _ => toU P) ?_ ?_ ?_ ?_
  · intro P hP
    rcases Finset.mem_filter.mp hP with ⟨hPi, hEqT, hDet⟩
    have hPMem := Fintype.mem_piFinset.mp hPi
    have hUBox : ∀ i : Fin 18, toU P i ∈ openBox n := fun i => by
      dsimp [toU]; split_ifs
      · exact (Finset.mem_product.mp (hPMem ⟨i.1 / 2, by omega⟩)).1
      · exact (Finset.mem_product.mp (hPMem ⟨i.1 / 2, by omega⟩)).2
    have hSP := hSumPair P
    rw [← hSP.1, ← hSP.2] at hEqT
    have hSumEq := (toTorus40_sum_eq_iff hn hUBox hw).mp hEqT
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hUBox, ?_, hSumEq.1, hSumEq.2⟩
    intro m
    have h0 : toU P ⟨2 * m.1, by omega⟩ = (P m).1 := by dsimp [toU]; rw [if_pos (by omega)]; congr 2; ext; dsimp; omega
    have h1 : toU P ⟨2 * m.1 + 1, by omega⟩ = (P m).2 := by dsimp [toU]; rw [if_neg (by omega)]; congr 2; ext; dsimp; omega
    rw [h0, h1]; exact hDet m
  · intro P₁ _ P₂ _ hEq
    funext m
    have h0 := congrFun hEq ⟨2 * m.1, by omega⟩
    have h1 := congrFun hEq ⟨2 * m.1 + 1, by omega⟩
    have hE0 : ∀ P, toU P ⟨2 * m.1, by omega⟩ = (P m).1 := fun P => by dsimp [toU]; rw [if_pos (by omega)]; congr 2; ext; dsimp; omega
    have hE1 : ∀ P, toU P ⟨2 * m.1 + 1, by omega⟩ = (P m).2 := fun P => by dsimp [toU]; rw [if_neg (by omega)]; congr 2; ext; dsimp; omega
    rw [hE0, hE0] at h0; rw [hE1, hE1] at h1
    exact Prod.ext h0 h1
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huPi, hDet, hS1, hS2⟩
    have huB := Fintype.mem_piFinset.mp huPi
    let P : Fin 9 → (ℤ × ℤ) × (ℤ × ℤ) := fun m => (u ⟨2 * m.1, by omega⟩, u ⟨2 * m.1 + 1, by omega⟩)
    have hToU : toU P = u := by
      funext i; dsimp [toU, P]; split_ifs with hE
      · congr 1; ext; dsimp; omega
      · congr 1; ext; dsimp; omega
    have hSP := hSumPair P; rw [hToU] at hSP
    refine ⟨P, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun m => Finset.mem_product.mpr ⟨huB _, huB _⟩,
      by rw [← hSP.1, ← hSP.2, hS1, hS2], hDet⟩, hToU⟩
  · intro P _
    refine Finset.prod_congr rfl fun m _ => ?_
    have h0 : toU P ⟨2 * m.1, by omega⟩ = (P m).1 := by dsimp [toU]; rw [if_pos (by omega)]; congr 2; ext; dsimp; omega
    have h1 : toU P ⟨2 * m.1 + 1, by omega⟩ = (P m).2 := by dsimp [toU]; rw [if_neg (by omega)]; congr 2; ext; dsimp; omega
    rw [h0, h1]

set_option maxHeartbeats 800000 in
/-- **Step 4A (`norm_p18Sm_sub_le_of_mode_bound`)**:
    Expands `p18Sm(..., x, z) - p18Sm(..., x, z')` into `Fin 17 → boxK ×ˢ boxK`, normalizes each
    ray-constant Fourier coefficient by `W(k₁, k₂) = M² * tentCoeff M k₁ * tentCoeff M k₂`,
    and applies `sum_U18_mod_eq_fourier_inversion` + the shifted 9-block mode bound! -/
lemma norm_p18Sm_sub_le_of_mode_bound {n M K : ℕ} (hn : 1 ≤ n) (hM : 2 ≤ M) (hK : 1 ≤ K)
    {E_lo ε_bad η ε_mode : ℝ} (hη : 0 < η) (hεMode : 0 ≤ ε_mode)
    (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly)
    (x z z' : Fin n × Fin n)
    (hModeBound :
      let N := 40 * n
      haveI : NeZero N := ⟨by omega⟩
      let w : ℤ × ℤ := ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
      let w' : ℤ × ℤ := ((z'.1.1 : ℤ) - (x.1.1 : ℤ), (z'.2.1 : ℤ) - (x.2.1 : ℤ))
      ∀ (φ₁ φ₂ : Fin 9 → ℤ × ℤ → ℂ),
        (∀ m e, ‖φ₁ m e‖ ≤ 1) → (∀ m e, ‖φ₂ m e‖ ≤ 1) →
      ∀ (r s : Fin 9 → ℤ × ℤ),
        (∀ m, |((r m).1 : ℝ)| ≤ ((17 * K : ℕ) : ℝ) ∧ |((r m).2 : ℝ)| ≤ ((17 * K : ℕ) : ℝ)) →
        (∀ m, |((s m).1 : ℝ)| ≤ ((17 * K : ℕ) : ℝ) ∧ |((s m).2 : ℝ)| ≤ ((17 * K : ℕ) : ℝ)) →
      let B_hat := fun (m : Fin 9) (ξ : ZMod N × ZMod N) =>
        dft2D N (embedTorusC N n (block2ModZ N n
          (K0Mod n E_lo (φ₁ m)) (K0Mod n E_lo (φ₂ m))
          (toTorus N (r m)) (toTorus N (s m)))) ξ
      ‖((1 : ℂ) / ((N : ℂ) ^ 2)) *
        ∑ ξ : ZMod N × ZMod N,
          (∏ m : Fin 9, B_hat m ξ) * (chi2D N ξ (toTorus N w) - chi2D N ξ (toTorus N w'))‖ ≤
        ε_mode * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2)) :
    ‖p18Sm E_lo ε_bad η M K P_v P_m x z - p18Sm E_lo ε_bad η M K P_v P_m x z'‖ ≤
      ((M : ℝ) ^ 34) * ε_mode * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2) := by
  let N := 40 * n
  haveI : NeZero N := ⟨by omega⟩
  set boxK : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  set boxK2 : Finset (ℤ × ℤ) := boxK ×ˢ boxK
  set W : ℤ × ℤ → ℝ := fun kv => (M : ℝ) ^ 2 * tentCoeff M kv.1 * tentCoeff M kv.2
  have hWNN : ∀ kv, 0 ≤ W kv := fun kv => mul_nonneg (mul_nonneg (sq_nonneg _) (tentCoeff_nonneg M kv.1)) (tentCoeff_nonneg M kv.2)
  have hWSum : ∑ kv ∈ boxK2, W kv ≤ (M : ℝ) ^ 2 := by
    have h1D := (tentTrigPoly_approx hM hK).1
    have hSum1 : ∑ k ∈ boxK, tentCoeff M k ≤ 1 := by
      rwa [Finset.sum_congr rfl fun k _ => abs_of_nonneg (tentCoeff_nonneg M k)] at h1D
    dsimp [boxK2, W]; rw [Finset.sum_product]
    have hFact : ∑ k₁ ∈ boxK, ∑ k₂ ∈ boxK, (M : ℝ) ^ 2 * tentCoeff M k₁ * tentCoeff M k₂ =
        (M : ℝ) ^ 2 * (∑ k₁ ∈ boxK, tentCoeff M k₁) * (∑ k₂ ∈ boxK, tentCoeff M k₂) := by
      symm; rw [Finset.mul_sum (a := (M : ℝ) ^ 2), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => by rw [Finset.mul_sum]
    rw [hFact]
    calc (M : ℝ) ^ 2 * (∑ k₁ ∈ boxK, tentCoeff M k₁) * (∑ k₂ ∈ boxK, tentCoeff M k₂)
        ≤ (M : ℝ) ^ 2 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSum1 (sq_nonneg _)) hSum1
            (Finset.sum_nonneg fun _ _ => tentCoeff_nonneg M _) (by positivity)
      _ = (M : ℝ) ^ 2 := by ring
  -- Cumulative shift `cumShift k i = ∑_{j₀ ≥ i} k j₀` (`≤ 17 * K`):
  let cumShift : (Fin 17 → ℤ × ℤ) → Fin 18 → ℤ × ℤ := fun k i =>
    (∑ j₀ ∈ Finset.univ.filter (fun j₀ : Fin 17 => i.1 ≤ j₀.1), (k j₀).1,
     ∑ j₀ ∈ Finset.univ.filter (fun j₀ : Fin 17 => i.1 ≤ j₀.1), (k j₀).2)
  have hShiftBd : ∀ (k : Fin 17 → ℤ × ℤ), (∀ j₀, k j₀ ∈ boxK2) → ∀ i : Fin 18,
      |((cumShift k i).1 : ℝ)| ≤ ((17 * K : ℕ) : ℝ) ∧ |((cumShift k i).2 : ℝ)| ≤ ((17 * K : ℕ) : ℝ) := fun k hk i => by
    have hOne : ∀ (f : Fin 17 → ℤ), (∀ j₀, |((f j₀) : ℝ)| ≤ (K : ℝ)) →
        |((∑ j₀ ∈ Finset.univ.filter (fun j₀ : Fin 17 => i.1 ≤ j₀.1), f j₀ : ℤ) : ℝ)| ≤ ((17 * K : ℕ) : ℝ) := fun f hf => by
      rw [Int.cast_sum]
      set S := Finset.univ.filter (fun j₀ : Fin 17 => i.1 ≤ j₀.1)
      have hC : (S.card : ℝ) ≤ 17 := by exact_mod_cast le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
      calc |∑ j₀ ∈ S, (f j₀ : ℝ)| ≤ ∑ j₀ ∈ S, |(f j₀ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j₀ ∈ S, (K : ℝ) := Finset.sum_le_sum fun j₀ _ => hf j₀
        _ = (S.card : ℝ) * (K : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 17 * (K : ℝ) := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
        _ = ((17 * K : ℕ) : ℝ) := by push_cast; ring
    exact ⟨hOne (fun j₀ => (k j₀).1) (fun j₀ => by
        have hB := Finset.mem_Icc.mp (Finset.mem_product.mp (hk j₀)).1
        exact abs_le.mpr ⟨by exact_mod_cast hB.1, by exact_mod_cast hB.2⟩),
      hOne (fun j₀ => (k j₀).2) (fun j₀ => by
        have hB := Finset.mem_Icc.mp (Finset.mem_product.mp (hk j₀)).2
        exact abs_le.mpr ⟨by exact_mod_cast hB.1, by exact_mod_cast hB.2⟩)⟩
  -- Normalized unit-bounded ray-constant modulations `φ₁ k`, `φ₂ k`:
  let cStep : Fin 17 → ℤ × ℤ → ℤ × ℤ → ℂ := fun j₀ kv e =>
    tent2DTrigCoeff M (periodize40 (p18StepFun P_v P_m ε_bad η j₀ e)) kv.1 kv.2
  have hcStepLe : ∀ j₀ kv e, ‖cStep j₀ kv e‖ ≤ W kv := fun j₀ kv e => by
    have hF1 : ∀ p, |p18StepFun P_v P_m ε_bad η j₀ e p| ≤ 1 := fun p => by
      have hB := p18StepFun_bounds P_v P_m (ε_bad := ε_bad) hη j₀ e p
      rw [abs_of_nonneg hB.1]; exact hB.2
    exact norm_tent2DTrigCoeff_le _ (abs_periodize40_le_one hF1) kv.1 kv.2
  let φStep : Fin 17 → ℤ × ℤ → ℤ × ℤ → ℂ := fun j₀ kv e =>
    if W kv = 0 then 0 else cStep j₀ kv e / (W kv : ℂ)
  have hφStepBd : ∀ j₀ kv e, ‖φStep j₀ kv e‖ ≤ 1 := fun j₀ kv e => by
    dsimp [φStep]; split_ifs with h0
    · simp
    · have hWPos : 0 < W kv := lt_of_le_of_ne (hWNN kv) (Ne.symm h0)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWPos, div_le_one hWPos]
      exact hcStepLe j₀ kv e
  have hcStepEq : ∀ j₀ kv e, cStep j₀ kv e = (W kv : ℂ) * φStep j₀ kv e := fun j₀ kv e => by
    dsimp [φStep]; split_ifs with h0
    · have hNorm0 : ‖cStep j₀ kv e‖ = 0 := le_antisymm (h0 ▸ hcStepLe j₀ kv e) (norm_nonneg _)
      rw [norm_eq_zero.mp hNorm0, h0, Complex.ofReal_zero, zero_mul]
    · have hNe : (W kv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      exact (mul_div_cancel₀ _ hNe).symm
  let φ₁ : (Fin 17 → ℤ × ℤ) → Fin 9 → ℤ × ℤ → ℂ := fun k m e =>
    if h0 : m.1 = 0 then (chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) e : ℂ)
    else φStep ⟨2 * m.1 - 1, by omega⟩ (k ⟨2 * m.1 - 1, by omega⟩) e
  let φ₂ : (Fin 17 → ℤ × ℤ) → Fin 9 → ℤ × ℤ → ℂ := fun k m e =>
    φStep ⟨2 * m.1, by omega⟩ (k ⟨2 * m.1, by omega⟩) e
  have hφ₁Bd : ∀ k m e, ‖φ₁ k m e‖ ≤ 1 := fun k m e => by
    dsimp [φ₁]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (chordLen_nonneg _ _ _)]
      exact chordLen_le_one (P_m 0).measurableSet _ _
    · exact hφStepBd _ _ _
  have hφ₂Bd : ∀ k m e, ‖φ₂ k m e‖ ≤ 1 := fun k m e => hφStepBd _ _ _
  let rShift : (Fin 17 → ℤ × ℤ) → Fin 9 → ℤ × ℤ := fun k m => cumShift k ⟨2 * m.1, by omega⟩
  let sShift : (Fin 17 → ℤ × ℤ) → Fin 9 → ℤ × ℤ := fun k m => cumShift k ⟨2 * m.1 + 1, by omega⟩
  -- Key identity: for ANY endpoint `y : Fin n × Fin n`, `p18Sm(..., x, y)` expands over `k ∈ piFinset boxK2`:
  have hExpand : ∀ (y : Fin n × Fin n),
      let wy : ℤ × ℤ := ((y.1.1 : ℤ) - (x.1.1 : ℤ), (y.2.1 : ℤ) - (x.2.1 : ℤ))
      p18Sm E_lo ε_bad η M K P_v P_m x y =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin 17 => boxK2),
        ((∏ j₀ : Fin 17, (W (k j₀) : ℂ)) * (∏ j₀ : Fin 17, chi2D N (toTorus N (k j₀)) (toTorus N ((x.1.1 : ℤ), (x.2.1 : ℤ))))) *
        (((1 : ℂ) / ((N : ℂ) ^ 2)) * ∑ ξ : ZMod N × ZMod N,
          (∏ m : Fin 9, dft2D N (embedTorusC N n (block2ModZ N n
            (K0Mod n E_lo (φ₁ k m)) (K0Mod n E_lo (φ₂ k m))
            (toTorus N (rShift k m)) (toTorus N (sShift k m)))) ξ) *
          chi2D N ξ (toTorus N wy)) := fun y => by
    intro wy
    have hwyBox : wy ∈ openBox n := mem_openBox_iff.mpr ⟨by have := y.1.2; have := x.1.2; dsimp [wy]; omega,
      by have := y.2.2; have := x.2.2; dsimp [wy]; omega⟩
    have hInv : ∀ k : Fin 17 → ℤ × ℤ,
        ((1 : ℂ) / ((N : ℂ) ^ 2)) * ∑ ξ : ZMod N × ZMod N,
          (∏ m : Fin 9, dft2D N (embedTorusC N n (block2ModZ N n
            (K0Mod n E_lo (φ₁ k m)) (K0Mod n E_lo (φ₂ k m))
            (toTorus N (rShift k m)) (toTorus N (sShift k m)))) ξ) *
          chi2D N ξ (toTorus N wy) =
        ∑ u ∈ U18 n wy,
          ∏ m : Fin 9,
            (K0Mod n E_lo (φ₁ k m) (u ⟨2 * m.1, by omega⟩) * chi2D N (toTorus N (rShift k m)) (toTorus N (u ⟨2 * m.1, by omega⟩))) *
            (K0Mod n E_lo (φ₂ k m) (u ⟨2 * m.1 + 1, by omega⟩) * chi2D N (toTorus N (sShift k m)) (toTorus N (u ⟨2 * m.1 + 1, by omega⟩))) := fun k =>
      sum_U18_mod_eq_fourier_inversion hn (fun m => K0Mod n E_lo (φ₁ k m)) (fun m => K0Mod n E_lo (φ₂ k m))
        (fun m _ hw => K0Mod_eq_zero_of_not_box hw) (fun m => toTorus N (rShift k m)) (fun m => toTorus N (sShift k m)) hwyBox
    simp_rw [hInv, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold p18Sm; dsimp only
    refine Finset.sum_congr rfl fun u _ => ?_
    -- Inside a fixed `u ∈ U18 n wy`, expand `∏ j₀ : Fin 17, tent2DTrigEval` over `k ∈ piFinset boxK2`:
    have hTrigChi : ∀ j₀ : Fin 17,
        tent2DTrigEval M K (periodize40 (p18StepFun P_v P_m ε_bad η j₀ (primVec (u ⟨j₀.1 + 1, by omega⟩))))
          (((spinePos18 x u (j₀.1 + 1)).1 : ℝ) / (40 * (n : ℝ)), ((spinePos18 x u (j₀.1 + 1)).2 : ℝ) / (40 * (n : ℝ))) =
        ∑ kv ∈ boxK2, cStep j₀ kv (primVec (u ⟨j₀.1 + 1, by omega⟩)) *
          chi2D N (toTorus N kv) (toTorus N (spinePos18 x u (j₀.1 + 1))) := fun j₀ => by
      unfold tent2DTrigEval; dsimp only [boxK2, boxK, cStep]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      congr 1; symm
      have hE := chi2D_toTorus_eq_exp (N := N) (k₁, k₂) (spinePos18 x u (j₀.1 + 1))
      have hNCast : ((N : ℝ) : ℝ) = 40 * (n : ℝ) := by dsimp [N]; push_cast; ring
      rw [hNCast] at hE; exact hE
    simp_rw [hTrigChi, Finset.mul_sum]
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    -- Phase factoring identity: `∏ j₀, χ_{k j₀}(spinePos18 x u (j₀+1)) = (∏ j₀, χ_{k j₀}(x)) * ∏ i, χ_{cumShift k i}(u i)`:
    have hPhase : ∏ j₀ : Fin 17, chi2D N (toTorus N (k j₀)) (toTorus N (spinePos18 x u (j₀.1 + 1))) =
        (∏ j₀ : Fin 17, chi2D N (toTorus N (k j₀)) (toTorus N ((x.1.1 : ℤ), (x.2.1 : ℤ)))) *
        ∏ i : Fin 18, chi2D N (toTorus N (cumShift k i)) (toTorus N (u i)) := by
      have hOne : ∀ j₀ : Fin 17,
          chi2D N (toTorus N (k j₀)) (toTorus N (spinePos18 x u (j₀.1 + 1))) =
          chi2D N (toTorus N (k j₀)) (toTorus N ((x.1.1 : ℤ), (x.2.1 : ℤ))) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 ≤ j₀.1), chi2D N (toTorus N (k j₀)) (toTorus N (u i)) := fun j₀ => by
        unfold spinePos18
        have hF : Finset.univ.filter (fun i : Fin 18 => i.1 < j₀.1 + 1) =
            Finset.univ.filter (fun i : Fin 18 => i.1 ≤ j₀.1) := by ext i; simp [Nat.lt_succ_iff]
        rw [hF]
        have hAdd : toTorus N (((x.1.1 : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 ≤ j₀.1), (u i).1),
            ((x.2.1 : ℤ) + ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 ≤ j₀.1), (u i).2)) =
            toTorus N ((x.1.1 : ℤ), (x.2.1 : ℤ)) +
            toTorus N (∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 ≤ j₀.1), (u i).1,
                       ∑ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 ≤ j₀.1), (u i).2) := by
          unfold toTorus; exact Prod.ext (by dsimp; push_cast; rfl) (by dsimp; push_cast; rfl)
        rw [hAdd, chi2D_add_right]; congr 1
        have hS : ∀ s : Finset (Fin 18),
            chi2D N (toTorus N (k j₀)) (toTorus N (∑ i ∈ s, (u i).1, ∑ i ∈ s, (u i).2)) =
            ∏ i ∈ s, chi2D N (toTorus N (k j₀)) (toTorus N (u i)) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [toTorus, chi2D_zero_right]
          | @insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ← ih, ← chi2D_add_right]
            congr 1; unfold toTorus; exact Prod.ext (by dsimp; push_cast; rfl) (by dsimp; push_cast; rfl)
        exact hS _
      rw [Finset.prod_congr rfl fun j₀ _ => hOne j₀, Finset.prod_mul_distrib]
      apply congrArg ((∏ j₀ : Fin 17, chi2D N (toTorus N (k j₀)) (toTorus N ((x.1.1 : ℤ), (x.2.1 : ℤ)))) * ·)
      have hSwap : ∏ j₀ : Fin 17, ∏ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 ≤ j₀.1),
            chi2D N (toTorus N (k j₀)) (toTorus N (u i)) =
          ∏ i : Fin 18, ∏ j₀ ∈ Finset.univ.filter (fun j₀ : Fin 17 => i.1 ≤ j₀.1),
            chi2D N (toTorus N (k j₀)) (toTorus N (u i)) := by
        have hIf1 : ∀ j₀ : Fin 17,
            ∏ i ∈ Finset.univ.filter (fun i : Fin 18 => i.1 ≤ j₀.1), chi2D N (toTorus N (k j₀)) (toTorus N (u i)) =
            ∏ i : Fin 18, if i.1 ≤ j₀.1 then chi2D N (toTorus N (k j₀)) (toTorus N (u i)) else 1 := fun j₀ =>
          Finset.prod_filter _ _
        have hIf2 : ∀ i : Fin 18,
            ∏ j₀ ∈ Finset.univ.filter (fun j₀ : Fin 17 => i.1 ≤ j₀.1), chi2D N (toTorus N (k j₀)) (toTorus N (u i)) =
            ∏ j₀ : Fin 17, if i.1 ≤ j₀.1 then chi2D N (toTorus N (k j₀)) (toTorus N (u i)) else 1 := fun i =>
          Finset.prod_filter _ _
        simp_rw [hIf1, hIf2]; exact Finset.prod_comm
      rw [hSwap]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hS : ∀ s : Finset (Fin 17),
          ∏ j₀ ∈ s, chi2D N (toTorus N (k j₀)) (toTorus N (u i)) =
          chi2D N (toTorus N (∑ j₀ ∈ s, (k j₀).1, ∑ j₀ ∈ s, (k j₀).2)) (toTorus N (u i)) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [toTorus, chi2D_zero_left]
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, ← chi2D_add_left]
          congr 1; unfold toTorus; exact Prod.ext (by dsimp; push_cast; rfl) (by dsimp; push_cast; rfl)
      exact hS _
    -- Match 18-factor product against 9-block product:
    have hPairProd : ∀ (g18 : Fin 18 → ℂ),
        ∏ i : Fin 18, g18 i = ∏ m : Fin 9, (g18 ⟨2 * m.1, by omega⟩ * g18 ⟨2 * m.1 + 1, by omega⟩) := fun g18 => by
      let e : Fin 9 × Bool ≃ Fin 18 :=
        { toFun := fun ⟨m, b⟩ => if b then ⟨2 * m.1 + 1, by omega⟩ else ⟨2 * m.1, by omega⟩
          invFun := fun i => (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
          left_inv := fun ⟨m, b⟩ => by
            cases b
            · exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; simp [show (2 * m.1) % 2 ≠ 1 by omega])
            · exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; simp [show (2 * m.1 + 1) % 2 = 1 by omega])
          right_inv := fun i => by
            by_cases h1 : i.1 % 2 = 1
            · simp [h1]; ext; dsimp; omega
            · simp [h1]; ext; dsimp; omega }
      rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun m _ => by rw [Fintype.prod_bool, mul_comm]; rfl
    have hRHS_pair :
        ∏ m : Fin 9,
          (K0Mod n E_lo (φ₁ k m) (u ⟨2 * m.1, by omega⟩) * chi2D N (toTorus N (rShift k m)) (toTorus N (u ⟨2 * m.1, by omega⟩))) *
          (K0Mod n E_lo (φ₂ k m) (u ⟨2 * m.1 + 1, by omega⟩) * chi2D N (toTorus N (sShift k m)) (toTorus N (u ⟨2 * m.1 + 1, by omega⟩))) =
        ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ) *
        (∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ) * φStep j₀ (k j₀) (primVec (u ⟨j₀.1 + 1, by omega⟩))) *
        (∏ i : Fin 18, chi2D N (toTorus N (cumShift k i)) (toTorus N (u i))) := by
      let facK : Fin 18 → ℂ := fun i =>
        if h0 : i.1 = 0 then ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ)
        else (K0 n E_lo (u i) : ℂ) * φStep ⟨i.1 - 1, by omega⟩ (k ⟨i.1 - 1, by omega⟩) (primVec (u i))
      have hF18 : ∏ i : Fin 18, facK i =
          ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ) *
          ∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ) * φStep j₀ (k j₀) (primVec (u ⟨j₀.1 + 1, by omega⟩)) := by
        rw [Fin.prod_univ_succ (f := facK)]
        have h0 : facK 0 = ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ) := by
          simp [facK]
        rw [h0]; congr 1
      rw [← hF18, ← Finset.prod_mul_distrib, hPairProd]
      refine Finset.prod_congr rfl fun m _ => ?_
      have hEv : K0Mod n E_lo (φ₁ k m) (u ⟨2 * m.1, by omega⟩) = facK ⟨2 * m.1, by omega⟩ := by
        by_cases hm0 : m = 0
        · subst hm0; simp [K0Mod, φ₁, facK, Complex.ofReal_mul]
        · have hmV : m.1 ≠ 0 := fun h => hm0 (Fin.ext h)
          simp [K0Mod, φ₁, facK, hm0, hmV]
      have hOd : K0Mod n E_lo (φ₂ k m) (u ⟨2 * m.1 + 1, by omega⟩) = facK ⟨2 * m.1 + 1, by omega⟩ := by
        simp [K0Mod, φ₂, facK]
      rw [hEv, hOd]
    rw [hRHS_pair]
    have hLHS_rew :
        ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ) *
        ∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ) *
          (cStep j₀ (k j₀) (primVec (u ⟨j₀.1 + 1, by omega⟩)) *
            chi2D N (toTorus N (k j₀)) (toTorus N (spinePos18 x u (j₀.1 + 1)))) =
        ((K0 n E_lo (u 0) * chordLen (P_m 0).toSet ((x.1.1 : ℝ) / (n : ℝ), (x.2.1 : ℝ) / (n : ℝ)) (primVec (u 0)) : ℝ) : ℂ) *
        (∏ j₀ : Fin 17, (W (k j₀) : ℂ)) *
        (∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ) * φStep j₀ (k j₀) (primVec (u ⟨j₀.1 + 1, by omega⟩))) *
        (∏ j₀ : Fin 17, chi2D N (toTorus N (k j₀)) (toTorus N (spinePos18 x u (j₀.1 + 1)))) := by
      have hP : ∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ) *
            (cStep j₀ (k j₀) (primVec (u ⟨j₀.1 + 1, by omega⟩)) *
              chi2D N (toTorus N (k j₀)) (toTorus N (spinePos18 x u (j₀.1 + 1)))) =
          (∏ j₀ : Fin 17, (W (k j₀) : ℂ)) *
          (∏ j₀ : Fin 17, (K0 n E_lo (u ⟨j₀.1 + 1, by omega⟩) : ℂ) * φStep j₀ (k j₀) (primVec (u ⟨j₀.1 + 1, by omega⟩))) *
          (∏ j₀ : Fin 17, chi2D N (toTorus N (k j₀)) (toTorus N (spinePos18 x u (j₀.1 + 1)))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j₀ _ => by rw [hcStepEq j₀ (k j₀) (primVec (u ⟨j₀.1 + 1, by omega⟩))]; ring
      rw [hP]; ring
    rw [hLHS_rew, hPhase]; ring
  -- Subtract `hExpand z` and `hExpand z'`, apply triangle inequality + `hModeBound`!
  rw [hExpand z, hExpand z', ← Finset.sum_sub_distrib]
  set T18 : ℝ := ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2)
  have hT18NN : 0 ≤ T18 := by
    have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    dsimp [T18]; positivity
  have hEachK : ∀ k ∈ Fintype.piFinset (fun _ : Fin 17 => boxK2),
      ‖((∏ j₀ : Fin 17, (W (k j₀) : ℂ)) * (∏ j₀ : Fin 17, chi2D N (toTorus N (k j₀)) (toTorus N ((x.1.1 : ℤ), (x.2.1 : ℤ))))) *
          (((1 : ℂ) / ((N : ℂ) ^ 2)) * ∑ ξ : ZMod N × ZMod N,
            (∏ m : Fin 9, dft2D N (embedTorusC N n (block2ModZ N n
              (K0Mod n E_lo (φ₁ k m)) (K0Mod n E_lo (φ₂ k m))
              (toTorus N (rShift k m)) (toTorus N (sShift k m)))) ξ) *
            chi2D N ξ (toTorus N ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ)))) -
       ((∏ j₀ : Fin 17, (W (k j₀) : ℂ)) * (∏ j₀ : Fin 17, chi2D N (toTorus N (k j₀)) (toTorus N ((x.1.1 : ℤ), (x.2.1 : ℤ))))) *
          (((1 : ℂ) / ((N : ℂ) ^ 2)) * ∑ ξ : ZMod N × ZMod N,
            (∏ m : Fin 9, dft2D N (embedTorusC N n (block2ModZ N n
              (K0Mod n E_lo (φ₁ k m)) (K0Mod n E_lo (φ₂ k m))
              (toTorus N (rShift k m)) (toTorus N (sShift k m)))) ξ) *
            chi2D N ξ (toTorus N ((z'.1.1 : ℤ) - (x.1.1 : ℤ), (z'.2.1 : ℤ) - (x.2.1 : ℤ))))‖ ≤
      (∏ j₀ : Fin 17, W (k j₀)) * (ε_mode * T18) := fun k hk => by
    have hkB := Fintype.mem_piFinset.mp hk
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [norm_mul, norm_mul, norm_prod, norm_prod]
    have hChiNorm : ∏ j₀ : Fin 17, ‖chi2D N (toTorus N (k j₀)) (toTorus N ((x.1.1 : ℤ), (x.2.1 : ℤ)))‖ = 1 :=
      Finset.prod_eq_one fun j₀ _ => norm_chi2D N _ _
    have hWNorm : ∏ j₀ : Fin 17, ‖(W (k j₀) : ℂ)‖ = ∏ j₀ : Fin 17, W (k j₀) :=
      Finset.prod_congr rfl fun j₀ _ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWNN _)]
    rw [hChiNorm, mul_one, hWNorm]
    have hMB := hModeBound (φ₁ k) (φ₂ k) (hφ₁Bd k) (hφ₂Bd k) (rShift k) (sShift k)
      (fun m => hShiftBd k hkB _) (fun m => hShiftBd k hkB _)
    have hMB' : ‖((1 : ℂ) / ((N : ℂ) ^ 2)) *
        ∑ ξ : ZMod N × ZMod N,
          (∏ m : Fin 9, dft2D N (embedTorusC N n (block2ModZ N n
            (K0Mod n E_lo (φ₁ k m)) (K0Mod n E_lo (φ₂ k m))
            (toTorus N (rShift k m)) (toTorus N (sShift k m)))) ξ) *
          (chi2D N ξ (toTorus N ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))) -
           chi2D N ξ (toTorus N ((z'.1.1 : ℤ) - (x.1.1 : ℤ), (z'.2.1 : ℤ) - (x.2.1 : ℤ))))‖ ≤
        ε_mode * T18 := by
      dsimp only [T18]; rw [← mul_div_assoc]; exact hMB
    exact mul_le_mul_of_nonneg_left hMB' (Finset.prod_nonneg fun _ _ => hWNN _)
  have hSumW17 : ∑ k ∈ Fintype.piFinset (fun _ : Fin 17 => boxK2), ∏ j₀ : Fin 17, W (k j₀) ≤ (M : ℝ) ^ 34 := by
    rw [← Finset.prod_univ_sum (t := fun _ : Fin 17 => boxK2) (f := fun _ kv => W kv)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (∑ kv ∈ boxK2, W kv) ^ 17 ≤ ((M : ℝ) ^ 2) ^ 17 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hWNN _) hWSum 17
      _ = (M : ℝ) ^ 34 := by ring
  calc _ ≤ ∑ k ∈ Fintype.piFinset (fun _ : Fin 17 => boxK2), (∏ j₀ : Fin 17, W (k j₀)) * (ε_mode * T18) :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum hEachK)
    _ = (∑ k ∈ Fintype.piFinset (fun _ : Fin 17 => boxK2), ∏ j₀ : Fin 17, W (k j₀)) * (ε_mode * T18) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (M : ℝ) ^ 34 * (ε_mode * T18) := mul_le_mul_of_nonneg_right hSumW17 (mul_nonneg hεMode hT18NN)
    _ = _ := by dsimp [T18]; ring

set_option maxHeartbeats 600000 in
/-- **MASTER LEMMA 3.8(ii) CONCRETE ARITHMETIC-SMOOTHNESS THEOREM FOR `P₁₈` (`exists_D0_path_arith_smooth_P18`)**:
    Given ANY finite family `ℱ : Finset StripPoly` (e.g., all Section 4.1 refined cells `paperRefinedStripPoly`),
    ANY Band-1 cutoff `R0 : ℕ`, ANY `η₁ ∈ (0, 1/7)`, ANY target tolerance `ε_arith > 0`, and ANY
    displacement envelope `c_shift * n^{1 - γ_shift}` (`γ_shift > 0`), constructs an EXPLICIT `n`-independent
    modulus `D₀ ≥ 1` (`D₀ = lcm(1..P₀)`) and threshold `N₀ ≥ 3` such that for EVERY `n ≥ N₀`,
    EVERY choice of 17 vertex polygons `P_v : Fin 17 → StripPoly` and 18 midpoint polygons `P_m : Fin 18 → StripPoly`
    drawn from `ℱ`, and EVERY `x, z, z' : Fin n × Fin n` with `x ≠ z`, `x ≠ z'`, `z ≡ z' (mod D₀)`,
    and `|z.i - z'.i| ≤ c_shift * n^{1 - γ_shift}`:
    ```
      |stripPolyPathCount R0 (n^{η₁}) P_v P_m x z - stripPolyPathCount R0 (n^{η₁}) P_v P_m x z'|
        ≤ ε_arith * (n² (1 + ln n))^{18} / n²!
    ```
    Zero `sorry`, zero `admit`, zero `native_decide`, strictly standard axioms! -/
theorem exists_D0_path_arith_smooth_P18
    (ℱ : Finset StripPoly) (R0 : ℕ)
    {η₁ ε_arith c_shift γ_shift : ℝ}
    (hη0 : 0 < η₁) (hη7 : η₁ < 1 / 7)
    (hε : 0 < ε_arith) (hcShift : 0 ≤ c_shift) (hγShift : 0 < γ_shift) :
    ∃ (D₀ N₀ : ℕ), 1 ≤ D₀ ∧ 3 ≤ N₀ ∧ ∀ n ≥ N₀,
      ∀ (P_v : Fin 17 → StripPoly) (P_m : Fin 18 → StripPoly),
        (∀ j, P_v j ∈ ℱ) → (∀ j, P_m j ∈ ℱ) →
      ∀ (x z z' : Fin n × Fin n), x ≠ z → x ≠ z' →
        (D₀ : ℤ) ∣ (z.1.1 : ℤ) - (z'.1.1 : ℤ) → (D₀ : ℤ) ∣ (z.2.1 : ℤ) - (z'.2.1 : ℤ) →
        |(((z.1.1 : ℤ) - (z'.1.1 : ℤ) : ℤ) : ℝ)| ≤ c_shift * (n : ℝ) ^ (1 - γ_shift) →
        |(((z.2.1 : ℤ) - (z'.2.1 : ℤ) : ℤ) : ℝ)| ≤ c_shift * (n : ℝ) ^ (1 - γ_shift) →
      |stripPolyPathCount R0 ((n : ℝ) ^ η₁) P_v P_m x z -
        stripPolyPathCount R0 ((n : ℝ) ^ η₁) P_v P_m x z'| ≤
        ε_arith * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2) := by
  -- 1. Uniform polygon family invariants (`≥ 1`):
  set L_len : ℝ := 1 + ∑ P ∈ ℱ, (P.allStrips.length : ℝ)
  set L_norm : ℝ := 1 + ∑ P ∈ ℱ, P.normalSum
  set L_inv : ℝ := 1 + ∑ P ∈ ℱ, P.invNormSum
  have hLlen1 : 1 ≤ L_len := by
    have : 0 ≤ ∑ P ∈ ℱ, (P.allStrips.length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp [L_len]; linarith
  have hLnorm1 : 1 ≤ L_norm := by
    have : 0 ≤ ∑ P ∈ ℱ, P.normalSum := Finset.sum_nonneg fun P _ => P.normalSum_pos.le
    dsimp [L_norm]; linarith
  have hInvNN : ∀ Q : StripPoly, 0 ≤ Q.invNormSum := fun Q => by
    unfold StripPoly.invNormSum
    exact List.sum_nonneg fun z hz => by
      rcases List.mem_map.mp hz with ⟨s, _, rfl⟩
      exact div_nonneg zero_le_one s.hNorm.le
  have hLinv1 : 1 ≤ L_inv := by
    have : 0 ≤ ∑ P ∈ ℱ, P.invNormSum := Finset.sum_nonneg fun P _ => hInvNN P
    dsimp [L_inv]; linarith
  have hMemLen : ∀ P ∈ ℱ, (P.allStrips.length : ℝ) ≤ L_len := fun P hP => by
    have := Finset.single_le_sum (f := fun Q : StripPoly => (Q.allStrips.length : ℝ)) (fun _ _ => Nat.cast_nonneg _) hP
    dsimp [L_len]; linarith
  have hMemNorm : ∀ P ∈ ℱ, P.normalSum ≤ L_norm := fun P hP => by
    have := Finset.single_le_sum (f := fun Q : StripPoly => Q.normalSum) (fun Q _ => Q.normalSum_pos.le) hP
    dsimp [L_norm]; linarith
  have hMemInv : ∀ P ∈ ℱ, P.invNormSum ≤ L_inv := fun P hP => by
    have := Finset.single_le_sum (f := fun Q : StripPoly => Q.invNormSum) (fun Q _ => hInvNN Q) hP
    dsimp [L_inv]; linarith
  -- 2. Uniform `O(1)` convolution bounds for `k = 4, 5, 7, 8, 9`:
  obtain ⟨C₄, N₄, hC4, hN4, hB4All⟩ := realConvK0_O1_bound (k := 4) (by omega) hη0 hη7
  obtain ⟨C₅, N₅, hC5, hN5, hB5All⟩ := realConvK0_O1_bound (k := 5) (by omega) hη0 hη7
  obtain ⟨C₇, N₇, hC7, hN7, hB7All⟩ := realConvK0_O1_bound (k := 7) (by omega) hη0 hη7
  obtain ⟨C₈, N₈, hC8, hN8, hB8All⟩ := realConvK0_O1_bound (k := 8) (by omega) hη0 hη7
  obtain ⟨C₉, N₉, hC9, hN9, hB9All⟩ := realConvK0_O1_bound (k := 9) (by omega) hη0 hη7
  set C_all : ℝ := max 1 (max C₄ (max C₅ (max C₇ (max C₈ C₉))))
  set N_conv : ℕ := max N₄ (max N₅ (max N₇ (max N₈ N₉)))
  have hCall1 : 1 ≤ C_all := le_max_left _ _
  have hCallPos : 0 < C_all := by linarith
  -- 3. Acyclic smoothing parameter chain `ε_bad → η → L_F → M → K`:
  set C_bad : ℝ := C_all * (17 * 12 * 36 * L_len + 17 * (12 : ℝ) ^ 9 * 72 * L_len) + 1
  have hCbadPos : 0 < C_bad := by dsimp [C_bad]; positivity
  set ε_bad : ℝ := ε_arith / (32 * C_bad)
  have hεBadPos : 0 < ε_bad := by dsimp [ε_bad]; positivity
  set C_col : ℝ := C_all * (17 * (12 : ℝ) ^ 9 * 48 * L_inv / ε_bad) + 1
  have hCcolPos : 0 < C_col := by dsimp [C_col]; positivity
  set η : ℝ := ε_arith / (32 * C_col)
  have hηPos : 0 < η := by dsimp [η]; positivity
  set L_F : ℝ := 2 * L_norm / η + 4 / ε_bad
  have hLFPos : 0 < L_F := by dsimp [L_F]; positivity
  set δ_tgt : ℝ := min 1 (ε_arith / (16 * 17 * (2 : ℝ) ^ 16 * C_all))
  have hδTgtPos : 0 < δ_tgt := lt_min zero_lt_one (by positivity)
  set M : ℕ := max 2 (Nat.ceil (2 * (40 * L_F + 80) / δ_tgt) + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMPos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set K : ℕ := max 1 (Nat.ceil (6 * (M : ℝ) ^ 3 / δ_tgt) + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKPos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDeltaLeTgt : (40 * L_F + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ) ≤ δ_tgt := by
    have hMGe : 2 * (40 * L_F + 80) / δ_tgt ≤ (M : ℝ) := by
      have hMLe : Nat.ceil (2 * (40 * L_F + 80) / δ_tgt) ≤ M :=
        le_trans (Nat.le_succ _) (le_max_right 2 _)
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hMLe)
    have hKGe : 6 * (M : ℝ) ^ 3 / δ_tgt ≤ (K : ℝ) := by
      have hKLe : Nat.ceil (6 * (M : ℝ) ^ 3 / δ_tgt) ≤ K :=
        le_trans (Nat.le_succ _) (le_max_right 1 _)
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hKLe)
    have h1 : (40 * L_F + 80) / (M : ℝ) ≤ δ_tgt / 2 := by
      rw [div_le_iff₀ hMPos]; have := (div_le_iff₀ hδTgtPos).mp hMGe; linarith
    have h2 : 3 * (M : ℝ) ^ 3 / (K : ℝ) ≤ δ_tgt / 2 := by
      rw [div_le_iff₀ hKPos]; have := (div_le_iff₀ hδTgtPos).mp hKGe; linarith
    linarith
  have hDeltaLe1 : (40 * L_F + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ) ≤ 1 :=
    le_trans hDeltaLeTgt (min_le_left _ _)
  -- 4. Shifted 9-block mode bound from `PathArithSmoothKernel`:
  set ε_mode : ℝ := ε_arith / (4 * (M : ℝ) ^ 34)
  have hεModePos : 0 < ε_mode := by dsimp [ε_mode]; positivity
  obtain ⟨D₀, N_mode, hD0, hNmode3, hModeAll⟩ :=
    exists_D0_shifted_nine_block_mod_D0_diff_le (η₁ := η₁) (C_N := 40) (ε_mode := ε_mode)
      (c_shift := c_shift) (γ_shift := γ_shift) hη0 hη7 (by norm_num) hεModePos hcShift hγShift (17 * K)
  -- 5. Asymptotic threshold `N_asymp` crushing all `1 / E_lo` and `1 / (1 + ln n)` remainders to `≤ ε_arith / 8` per endpoint:
  set C_rem_pow : ℝ := C_all * ((4 : ℝ) ^ 18 * 324 * 144 * 48) + 1
  set C_rem_log : ℝ := C_all *
    ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 +
     666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 +
     18 * 3 * (4 : ℝ) ^ 17 * 48 +
     17 * 12 * L_len * 16 +
     17 * (12 : ℝ) ^ 9 * L_len * 56) + 1
  have hCremPowPos : 0 < C_rem_pow := by dsimp [C_rem_pow]; positivity
  have hCremLogPos : 0 < C_rem_log := by dsimp [C_rem_log]; positivity
  have hEvPow : ∀ᶠ n : ℕ in Filter.atTop, max ((R0 : ℝ) + 1) (16 * C_rem_pow / ε_arith) ≤ (n : ℝ) ^ η₁ :=
    ((tendsto_rpow_atTop hη0).comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  have hEvLog : ∀ᶠ n : ℕ in Filter.atTop, 16 * C_rem_log / ε_arith ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N_pow, hNpow⟩ := Filter.eventually_atTop.mp hEvPow
  obtain ⟨N_log, hNlog⟩ := Filter.eventually_atTop.mp hEvLog
  set N₀ : ℕ := max (max N_conv N_mode) (max N_pow N_log)
  refine ⟨D₀, N₀, hD0, le_trans hNmode3 (le_trans (le_max_right _ _) (le_max_left _ _)),
    fun n hnGe P_v P_m hPvF hPmF x z z' hxz hxz' hMod1 hMod2 hDist1 hDist2 => ?_⟩
  have hnConv : N_conv ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe
  have hnMode : N_mode ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe
  have hnPow : N_pow ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnGe
  have hnLog : N_log ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnGe
  have hn3 : 3 ≤ n := le_trans hNmode3 hnMode
  have hn1 : 1 ≤ n := by omega
  set E_lo : ℝ := (n : ℝ) ^ η₁
  set B : ℝ := (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))
  set T18 : ℝ := B ^ 18 / ((n : ℝ) ^ 2)
  have hLogNN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
  have h1LogPos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hT18NN : 0 ≤ T18 := by dsimp [T18, B]; positivity
  have hPowBig := hNpow n hnPow
  have hR01 : (R0 : ℝ) + 1 ≤ E_lo := le_trans (le_max_left _ _) hPowBig
  have hR0Lt : (R0 : ℝ) < E_lo := by linarith
  have hElo1 : 1 ≤ E_lo := by have : (0 : ℝ) ≤ (R0 : ℝ) := Nat.cast_nonneg _; linarith
  have hEloPos : 0 < E_lo := by linarith
  have hCremPow : C_rem_pow / E_lo ≤ ε_arith / 16 := by
    have hGe : 16 * C_rem_pow / ε_arith ≤ E_lo := le_trans (le_max_right _ _) hPowBig
    rw [div_le_iff₀ hEloPos]; have := (div_le_iff₀ hε).mp hGe; linarith
  have hCremLog : C_rem_log / (1 + Real.log (n : ℝ)) ≤ ε_arith / 16 := by
    have hGe : 16 * C_rem_log / ε_arith ≤ 1 + Real.log (n : ℝ) := by linarith [hNlog n hnLog]
    rw [div_le_iff₀ h1LogPos]; have := (div_le_iff₀ hε).mp hGe; linarith
  have hB4 : ∀ w', realConvK0 n E_lo 4 w' ≤ C_all * B ^ 8 / ((n : ℝ) ^ 2) := fun w' =>
    le_trans (hB4All n (le_trans (le_max_left _ _) hnConv) w')
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_right _ _)) (by dsimp [B]; positivity)) (sq_nonneg _))
  have hB5 : ∀ w', realConvK0 n E_lo 5 w' ≤ C_all * B ^ 10 / ((n : ℝ) ^ 2) := fun w' =>
    le_trans (hB5All n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnConv) w')
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (by dsimp [B]; positivity)) (sq_nonneg _))
  have hB7 : ∀ w', realConvK0 n E_lo 7 w' ≤ C_all * B ^ 14 / ((n : ℝ) ^ 2) := fun w' =>
    le_trans (hB7All n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hnConv) w')
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (le_max_right _ _)) (by dsimp [B]; positivity)) (sq_nonneg _))
  have hB8 : ∀ w', realConvK0 n E_lo 8 w' ≤ C_all * B ^ 16 / ((n : ℝ) ^ 2) := fun w' =>
    le_trans (hB8All n (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hnConv) w')
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (le_max_right _ _)) (by dsimp [B]; positivity)) (sq_nonneg _))
  have hB9 : ∀ w', realConvK0 n E_lo 9 w' ≤ C_all * B ^ 18 / ((n : ℝ) ^ 2) := fun w' =>
    le_trans (hB9All n (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hnConv) w')
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (le_max_right _ _)) (by dsimp [B]; positivity)) (sq_nonneg _))
  -- Endpoint smoothing gap `‖exact(y) - p18Sm(y)‖ ≤ (ε_arith / 4) * T18` for any `y ≠ x`:
  have hGap : ∀ (y : Fin n × Fin n), x ≠ y →
      ‖(stripPolyPathCount R0 E_lo P_v P_m x y : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x y‖ ≤
        (ε_arith / 4) * T18 := fun y hxy => by
    have h1 := p18Raw_sub_exact_bounds hn1 hElo1 hR0Lt P_v P_m hxy hCallPos.le hB4 hB7 hB8
    have h2 := abs_p18Raw_sub_chord_le hn1 hElo1 P_v P_m x y hCallPos.le hB8
    have h3 := abs_p18Chord_sub_goodPlus_le hn1 hElo1 hεBadPos hηPos (by linarith) (by linarith)
      P_v P_m (fun j => hMemLen _ (hPvF j)) (fun j => hMemInv _ (hPvF j)) (fun j => hMemLen _ (hPmF j))
      x y hCallPos.le hB4 hB5 hB8
    have h4 := norm_p18GoodPlus_sub_p18Sm_le hn1 hM2 hK1 hεBadPos hηPos (by linarith)
      P_v P_m (fun j => hMemNorm _ (hPvF j)) x y hB9 hDeltaLe1
    have h1Abs : |stripPolyPathCount R0 E_lo P_v P_m x y - p18Raw hn1 E_lo P_v P_m x y| ≤
        C_all * T18 *
          ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2 +
           (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) +
           666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) := by
      rw [abs_sub_comm, abs_of_nonneg h1.1]; exact h1.2
    -- Bound each piece by `(ε_arith / 16) * T18`:
    have hPowInv : (1 : ℝ) / E_lo ^ 2 ≤ 1 / E_lo := by
      exact one_div_le_one_div_of_le hEloPos (by nlinarith)
    have hEloLog : (1 : ℝ) / (E_lo * (1 + Real.log (n : ℝ))) ≤ 1 / (1 + Real.log (n : ℝ)) :=
      one_div_le_one_div_of_le h1LogPos (le_mul_of_one_le_left h1LogPos.le hElo1)
    have h32Elo : (32 : ℝ) / E_lo + 24 ≤ 56 := by
      have : (32 : ℝ) / E_lo ≤ 32 := div_le_self (by norm_num) hElo1; linarith
    have hBadPart : C_all * (17 * 12 * L_len * (36 * ε_bad) + 17 * (12 : ℝ) ^ 9 * (72 * L_len * ε_bad)) ≤ ε_arith / 32 := by
      have hEq : C_all * (17 * 12 * L_len * (36 * ε_bad) + 17 * (12 : ℝ) ^ 9 * (72 * L_len * ε_bad)) =
          (C_all * (17 * 12 * 36 * L_len + 17 * (12 : ℝ) ^ 9 * 72 * L_len)) * ε_bad := by ring
      rw [hEq]
      have hLe : C_all * (17 * 12 * 36 * L_len + 17 * (12 : ℝ) ^ 9 * 72 * L_len) ≤ C_bad := by dsimp [C_bad]; linarith
      calc _ ≤ C_bad * ε_bad := mul_le_mul_of_nonneg_right hLe hεBadPos.le
        _ = ε_arith / 32 := by dsimp [ε_bad]; field_simp [hCbadPos.ne']
    have hColPart : C_all * (17 * (12 : ℝ) ^ 9 * (48 * η * L_inv / ε_bad)) ≤ ε_arith / 32 := by
      have hEq : C_all * (17 * (12 : ℝ) ^ 9 * (48 * η * L_inv / ε_bad)) =
          (C_all * (17 * (12 : ℝ) ^ 9 * 48 * L_inv / ε_bad)) * η := by ring
      rw [hEq]
      have hLe : C_all * (17 * (12 : ℝ) ^ 9 * 48 * L_inv / ε_bad) ≤ C_col := by dsimp [C_col]; linarith
      calc _ ≤ C_col * η := mul_le_mul_of_nonneg_right hLe hηPos.le
        _ = ε_arith / 32 := by dsimp [η]; field_simp [hCcolPos.ne']
    have hTrigPart : 17 * (2 : ℝ) ^ 16 * ((40 * L_F + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ)) * C_all ≤ ε_arith / 16 := by
      have hLe : (40 * L_F + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ) ≤ ε_arith / (16 * 17 * (2 : ℝ) ^ 16 * C_all) :=
        le_trans hDeltaLeTgt (min_le_right _ _)
      calc _ ≤ 17 * (2 : ℝ) ^ 16 * (ε_arith / (16 * 17 * (2 : ℝ) ^ 16 * C_all)) * C_all :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe (by positivity)) hCallPos.le
        _ = ε_arith / 16 := by field_simp [hCallPos.ne']
    have hPowPart : C_all * ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2) ≤ ε_arith / 16 := by
      have h1 : C_all * ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2) =
          (C_all * ((4 : ℝ) ^ 18 * 324 * 144 * 48)) * (1 / E_lo ^ 2) := by ring
      rw [h1]
      calc _ ≤ C_rem_pow * (1 / E_lo) :=
            mul_le_mul (by dsimp [C_rem_pow]; linarith) hPowInv (by positivity) hCremPowPos.le
        _ = C_rem_pow / E_lo := by ring
        _ ≤ ε_arith / 16 := hCremPow
    have hLogPart : C_all *
          ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) +
           666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ)) +
           18 * 3 * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ)) +
           17 * 12 * L_len * (16 / (E_lo * (1 + Real.log (n : ℝ)))) +
           17 * (12 : ℝ) ^ 9 * (L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ)))) ≤ ε_arith / 16 := by
      have hT1 : (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) ≤
          (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (1 + Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) h1LogPos (le_mul_of_one_le_left h1LogPos.le hElo1)
      have hT2 : 17 * 12 * L_len * (16 / (E_lo * (1 + Real.log (n : ℝ)))) ≤ 17 * 12 * L_len * 16 / (1 + Real.log (n : ℝ)) := by
        have hEq : 17 * 12 * L_len * (16 / (E_lo * (1 + Real.log (n : ℝ)))) =
            (17 * 12 * L_len * 16) / (E_lo * (1 + Real.log (n : ℝ))) := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_left (by positivity) h1LogPos (le_mul_of_one_le_left h1LogPos.le hElo1)
      have hT3 : 17 * (12 : ℝ) ^ 9 * (L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ))) ≤
          17 * (12 : ℝ) ^ 9 * L_len * 56 / (1 + Real.log (n : ℝ)) := by
        have hN : L_len * (32 / E_lo + 24) ≤ L_len * 56 := mul_le_mul_of_nonneg_left h32Elo (by linarith)
        have hD := div_le_div_of_nonneg_right hN h1LogPos.le
        have hM := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 17 * (12 : ℝ) ^ 9)
        linarith [show 17 * (12 : ℝ) ^ 9 * (L_len * 56 / (1 + Real.log (n : ℝ))) = 17 * (12 : ℝ) ^ 9 * L_len * 56 / (1 + Real.log (n : ℝ)) by ring]
      have hSumB : C_all *
            ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) +
             666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ)) +
             18 * 3 * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ)) +
             17 * 12 * L_len * (16 / (E_lo * (1 + Real.log (n : ℝ)))) +
             17 * (12 : ℝ) ^ 9 * (L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ)))) ≤
          C_rem_log / (1 + Real.log (n : ℝ)) := by
        have hAdd : (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) +
              666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ)) +
              18 * 3 * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ)) +
              17 * 12 * L_len * (16 / (E_lo * (1 + Real.log (n : ℝ)))) +
              17 * (12 : ℝ) ^ 9 * (L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ))) ≤
            ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 +
             666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 +
             18 * 3 * (4 : ℝ) ^ 17 * 48 +
             17 * 12 * L_len * 16 +
             17 * (12 : ℝ) ^ 9 * L_len * 56) / (1 + Real.log (n : ℝ)) := by
          have : ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 +
               666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 +
               18 * 3 * (4 : ℝ) ^ 17 * 48 +
               17 * 12 * L_len * 16 +
               17 * (12 : ℝ) ^ 9 * L_len * 56) / (1 + Real.log (n : ℝ)) =
              (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (1 + Real.log (n : ℝ)) +
              666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ)) +
              18 * 3 * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ)) +
              17 * 12 * L_len * 16 / (1 + Real.log (n : ℝ)) +
              17 * (12 : ℝ) ^ 9 * L_len * 56 / (1 + Real.log (n : ℝ)) := by ring
          linarith
        have hMul := mul_le_mul_of_nonneg_left hAdd hCallPos.le
        have hCLe : C_all * ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 +
            666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 +
            18 * 3 * (4 : ℝ) ^ 17 * 48 + 17 * 12 * L_len * 16 + 17 * (12 : ℝ) ^ 9 * L_len * 56) ≤ C_rem_log := by
          dsimp [C_rem_log]; linarith
        calc _ ≤ C_all * (((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 +
                  666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 +
                  18 * 3 * (4 : ℝ) ^ 17 * 48 + 17 * 12 * L_len * 16 +
                  17 * (12 : ℝ) ^ 9 * L_len * 56) / (1 + Real.log (n : ℝ))) := hMul
          _ = (C_all * ((4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 +
                  666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 +
                  18 * 3 * (4 : ℝ) ^ 17 * 48 + 17 * 12 * L_len * 16 +
                  17 * (12 : ℝ) ^ 9 * L_len * 56)) / (1 + Real.log (n : ℝ)) := by ring
          _ ≤ C_rem_log / (1 + Real.log (n : ℝ)) := div_le_div_of_nonneg_right hCLe h1LogPos.le
      exact le_trans hSumB hCremLog
    have hRealSum : |stripPolyPathCount R0 E_lo P_v P_m x y - p18GoodPlus E_lo ε_bad η P_v P_m x y| ≤
        (3 / 16 * ε_arith) * T18 := by
      have hT : |stripPolyPathCount R0 E_lo P_v P_m x y - p18GoodPlus E_lo ε_bad η P_v P_m x y| ≤
          |stripPolyPathCount R0 E_lo P_v P_m x y - p18Raw hn1 E_lo P_v P_m x y| +
          |p18Raw hn1 E_lo P_v P_m x y - p18Chord E_lo P_v P_m x y| +
          |p18Chord E_lo P_v P_m x y - p18GoodPlus E_lo ε_bad η P_v P_m x y| := by
        have hA := abs_add_le (stripPolyPathCount R0 E_lo P_v P_m x y - p18Raw hn1 E_lo P_v P_m x y)
          (p18Raw hn1 E_lo P_v P_m x y - p18Chord E_lo P_v P_m x y)
        have hB := abs_add_le (stripPolyPathCount R0 E_lo P_v P_m x y - p18Chord E_lo P_v P_m x y)
          (p18Chord E_lo P_v P_m x y - p18GoodPlus E_lo ε_bad η P_v P_m x y)
        rw [sub_add_sub_cancel] at hA hB; linarith
      have hCoef :
          C_all * ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2 +
            (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) +
            666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) +
          C_all * (18 * 3 * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) +
          C_all * (17 * 12 * L_len * (36 * ε_bad + 16 / (E_lo * (1 + Real.log (n : ℝ)))) +
            17 * (12 : ℝ) ^ 9 * (72 * L_len * ε_bad + 48 * η * L_inv / ε_bad +
              L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ)))) ≤ 3 / 16 * ε_arith := by
        linarith [hBadPart, hColPart, hPowPart, hLogPart]
      have hMulT := mul_le_mul_of_nonneg_right hCoef hT18NN
      dsimp only at h2 h3
      have hSumAlg :
          C_all * T18 *
            ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2 +
             (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) +
             666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) +
          C_all * T18 * (18 * 3 * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) +
          C_all * T18 * (17 * 12 * L_len * (36 * ε_bad + 16 / (E_lo * (1 + Real.log (n : ℝ)))) +
            17 * (12 : ℝ) ^ 9 * (72 * L_len * ε_bad + 48 * η * L_inv / ε_bad +
              L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ)))) =
          (C_all * ((4 : ℝ) ^ 18 * 324 * 144 * 48 / E_lo ^ 2 +
            (4 : ℝ) ^ 18 * 361 * 19 * ((2 * R0 + 1 : ℕ) : ℝ) ^ 2 * (12 : ℝ) ^ 9 / (E_lo * (1 + Real.log (n : ℝ))) +
            666 * (((2 * R0 + 1 : ℕ) : ℝ) ^ 2 + 1) * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) +
          C_all * (18 * 3 * (4 : ℝ) ^ 17 * 48 / (1 + Real.log (n : ℝ))) +
          C_all * (17 * 12 * L_len * (36 * ε_bad + 16 / (E_lo * (1 + Real.log (n : ℝ)))) +
            17 * (12 : ℝ) ^ 9 * (72 * L_len * ε_bad + 48 * η * L_inv / ε_bad +
              L_len * (32 / E_lo + 24) / (1 + Real.log (n : ℝ))))) * T18 := by ring
      linarith [hT, h1Abs, h2, h3, hSumAlg, hMulT]
    have hTriC : ‖(stripPolyPathCount R0 E_lo P_v P_m x y : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x y‖ ≤
        |stripPolyPathCount R0 E_lo P_v P_m x y - p18GoodPlus E_lo ε_bad η P_v P_m x y| +
        ‖(p18GoodPlus E_lo ε_bad η P_v P_m x y : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x y‖ := by
      have hSub : (stripPolyPathCount R0 E_lo P_v P_m x y : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x y =
          ((stripPolyPathCount R0 E_lo P_v P_m x y - p18GoodPlus E_lo ε_bad η P_v P_m x y : ℝ) : ℂ) +
          ((p18GoodPlus E_lo ε_bad η P_v P_m x y : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x y) := by push_cast; ring
      rw [hSub]
      calc _ ≤ ‖((stripPolyPathCount R0 E_lo P_v P_m x y - p18GoodPlus E_lo ε_bad η P_v P_m x y : ℝ) : ℂ)‖ +
                ‖(p18GoodPlus E_lo ε_bad η P_v P_m x y : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x y‖ := norm_add_le _ _
        _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h4Le : ‖(p18GoodPlus E_lo ε_bad η P_v P_m x y : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x y‖ ≤
        (ε_arith / 16) * T18 := by
      dsimp only at h4
      have h4Eq : 17 * (2 : ℝ) ^ 16 * ((40 * L_F + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ)) * (C_all * T18) =
          (17 * (2 : ℝ) ^ 16 * ((40 * L_F + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ)) * C_all) * T18 := by ring
      calc _ ≤ (17 * (2 : ℝ) ^ 16 * ((40 * L_F + 80) / (M : ℝ) + 3 * (M : ℝ) ^ 3 / (K : ℝ)) * C_all) * T18 := by
            linarith [h4, h4Eq]
        _ ≤ (ε_arith / 16) * T18 := mul_le_mul_of_nonneg_right hTrigPart hT18NN
    linarith [hTriC, hRealSum, h4Le]
  -- Core shifted 9-block mode bound `‖p18Sm(z) - p18Sm(z')‖ ≤ (ε_arith / 4) * T18`:
  have hSmDiff : ‖p18Sm E_lo ε_bad η M K P_v P_m x z - p18Sm E_lo ε_bad η M K P_v P_m x z'‖ ≤
      (ε_arith / 4) * T18 := by
    have hW1 : (((z.1.1 : ℤ) - (x.1.1 : ℤ)) - ((z'.1.1 : ℤ) - (x.1.1 : ℤ))) = (z.1.1 : ℤ) - (z'.1.1 : ℤ) := by ring
    have hW2 : (((z.2.1 : ℤ) - (x.2.1 : ℤ)) - ((z'.2.1 : ℤ) - (x.2.1 : ℤ))) = (z.2.1 : ℤ) - (z'.2.1 : ℤ) := by ring
    have hSm := norm_p18Sm_sub_le_of_mode_bound hn1 hM2 hK1 (E_lo := E_lo) (ε_bad := ε_bad) (ε_mode := ε_mode)
      hηPos hεModePos.le P_v P_m x z z' (fun φ₁ φ₂ hφ₁ hφ₂ r s hr hs => by
        haveI : NeZero (40 * n) := ⟨by omega⟩
        exact hModeAll n hnMode (40 * n) (by omega) (by push_cast; linarith) φ₁ φ₂ hφ₁ hφ₂ r s hr hs
          ((z.1.1 : ℤ) - (x.1.1 : ℤ), (z.2.1 : ℤ) - (x.2.1 : ℤ))
          ((z'.1.1 : ℤ) - (x.1.1 : ℤ), (z'.2.1 : ℤ) - (x.2.1 : ℤ))
          (by dsimp; rw [hW1]; exact hMod1) (by dsimp; rw [hW2]; exact hMod2)
          (by dsimp; rw [hW1]; exact hDist1) (by dsimp; rw [hW2]; exact hDist2))
    have hCancelM : (M : ℝ) ^ 34 * ε_mode = ε_arith / 4 := by
      dsimp [ε_mode]; field_simp [(pow_pos hMPos 34).ne']
    have hSmEq : (M : ℝ) ^ 34 * ε_mode * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2) =
        (M : ℝ) ^ 34 * ε_mode * T18 := by dsimp [T18, B]; ring
    calc _ ≤ (M : ℝ) ^ 34 * ε_mode * T18 := hSmEq ▸ hSm
      _ = (ε_arith / 4) * T18 := by rw [hCancelM]
  -- Combine `hGap z`, `hSmDiff`, `hGap z'` via triangle inequality (`3/4 * ε_arith * T18 ≤ ε_arith * T18`):
  have hTriAll : |stripPolyPathCount R0 E_lo P_v P_m x z - stripPolyPathCount R0 E_lo P_v P_m x z'| ≤
      ‖(stripPolyPathCount R0 E_lo P_v P_m x z : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x z‖ +
      ‖p18Sm E_lo ε_bad η M K P_v P_m x z - p18Sm E_lo ε_bad η M K P_v P_m x z'‖ +
      ‖(stripPolyPathCount R0 E_lo P_v P_m x z' : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x z'‖ := by
    have hCast : |stripPolyPathCount R0 E_lo P_v P_m x z - stripPolyPathCount R0 E_lo P_v P_m x z'| =
        ‖(stripPolyPathCount R0 E_lo P_v P_m x z : ℂ) - (stripPolyPathCount R0 E_lo P_v P_m x z' : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hCast]
    have hEq : (stripPolyPathCount R0 E_lo P_v P_m x z : ℂ) - (stripPolyPathCount R0 E_lo P_v P_m x z' : ℂ) =
        ((stripPolyPathCount R0 E_lo P_v P_m x z : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x z) +
        (p18Sm E_lo ε_bad η M K P_v P_m x z - p18Sm E_lo ε_bad η M K P_v P_m x z') +
        (p18Sm E_lo ε_bad η M K P_v P_m x z' - (stripPolyPathCount R0 E_lo P_v P_m x z' : ℂ)) := by ring
    rw [hEq]
    have h1 := norm_add_le
      (((stripPolyPathCount R0 E_lo P_v P_m x z : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x z) +
        (p18Sm E_lo ε_bad η M K P_v P_m x z - p18Sm E_lo ε_bad η M K P_v P_m x z'))
      (p18Sm E_lo ε_bad η M K P_v P_m x z' - (stripPolyPathCount R0 E_lo P_v P_m x z' : ℂ))
    have h2 := norm_add_le
      ((stripPolyPathCount R0 E_lo P_v P_m x z : ℂ) - p18Sm E_lo ε_bad η M K P_v P_m x z)
      (p18Sm E_lo ε_bad η M K P_v P_m x z - p18Sm E_lo ε_bad η M K P_v P_m x z')
    rw [norm_sub_rev] at h1
    linarith
  have hFinal : (3 / 4 : ℝ) * ε_arith * T18 ≤ ε_arith * T18 := by nlinarith
  have hRHS : ε_arith * T18 = ε_arith * ((n : ℝ) ^ 2 * (1 + Real.log (n : ℝ))) ^ 18 / ((n : ℝ) ^ 2) := by
    dsimp [T18, B]; ring
  linarith [hTriAll, hGap z hxz, hSmDiff, hGap z' hxz', hFinal, hRHS]

end NoThreeInLine.Analytic
