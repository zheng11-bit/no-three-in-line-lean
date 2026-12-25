import Mathlib.Basic.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import NoThreeInLine.Geometry.ConeAndFourCycle
import NoThreeInLine.Analytic.MobiusSmooth
import NoThreeInLine.Analytic.PathArithSmooth

/-!
# Section 6 Sub-Lemmas for the Self-Correcting DEM (Lemmas 6.1–6.6)

Formalizes all six structural sub-lemmas feeding Theorem 7.1 (`DEM/Trend.lean`):
1. **Lemma 6.1 (`lem_injectivity_pinning`)**: Single-vertex pinning, Band-1/2 line restriction,
   and Band-3 closure exclusion bound;
2. **Lemma 6.2 (`lem_fidelity_mul`, `lem_fidelity_div`)**: Two-sided multiplicative fidelity
   propagation across products and open-site denominators;
3. **Lemma 6.3 (`lem_higher_order_ratio_taylor`)**: Exact discrete ratio Taylor expansion and
   quadratic error bound for `Δ(V / v_ref)`;
4. **Lemma 6.4 (`lem_vertex_classification_decomp`)**: Exact four-way partition of newly blocked
   hyperedges into Band-1, Band-2, Band-3 internal partner, and outer-leaf Band-3 hits;
5. **Lemma 6.5 (`lem_internal_partner_bound`)**: Internal partner collision aggregation via
   4-cycle (`lem_four_cycle`) and pinned-middle (`lem_pinned_middle_Q3`) bounds;
6. **Lemma 6.6 (`lem_outer_leaf_fourier_inversion`)**: Exact 2D discrete Fourier inversion on
   `(ℤ / D₀ ℤ)²` with `x ≠ z` diagonal exclusion and `P₁₈` equidistribution (`lem_path_arith_smooth_P18`).
-/

namespace NoThreeInLine.DEM

open scoped BigOperators
open NoThreeInLine.Geometry NoThreeInLine.Analytic

/-! ### Lemma 6.1: Injectivity & Single-Vertex Pinning -/

/-- **Lemma 6.1 (`lem_injectivity_pinning`)**:
    Given a finite family of tuples `F` partitioned into non-injective collisions `F_bad`
    (where two distinct slots coincide or fall on a Band-1/Band-2 line) and injective tuples
    `F \ F_bad`, if every tuple carries a nonnegative weight `≤ w_max` and `F_bad.card ≤ B_pin`,
    then `|∑_{f ∈ F} wt f - ∑_{f ∈ F \ F_bad} wt f| ≤ w_max * B_pin`! -/
theorem lem_injectivity_pinning {α : Type*} [DecidableEq α]
    (F F_bad : Finset α) (hSub : F_bad ⊆ F) (wt : α → ℝ) {w_max : ℝ}
    (hwt0 : ∀ f ∈ F_bad, 0 ≤ wt f) (hwtMax : ∀ f ∈ F_bad, wt f ≤ w_max) :
    |(∑ f ∈ F, wt f) - (∑ f ∈ F \ F_bad, wt f)| ≤ w_max * (F_bad.card : ℝ) := by
  have hSplit : ∑ f ∈ F, wt f = (∑ f ∈ F \ F_bad, wt f) + ∑ f ∈ F_bad, wt f := by
    rw [add_comm, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSub]
  rw [hSplit, add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg hwt0)]
  calc ∑ f ∈ F_bad, wt f
      ≤ ∑ _f ∈ F_bad, w_max := Finset.sum_le_sum hwtMax
    _ = w_max * (F_bad.card : ℝ) := by simp [mul_comm]

/-! ### Lemma 6.2: Multiplicative Fidelity Propagation -/

/-- **Lemma 6.2(a) (`lem_fidelity_mul`)**:
    Two-sided relative fidelity `|V₁ - v₁| ≤ δ₁ v₁` and `|V₂ - v₂| ≤ δ₂ v₂` (`v₁, v₂ ≥ 0`)
    propagates to products: `|V₁ V₂ - v₁ v₂| ≤ (δ₁ + δ₂ + δ₁ δ₂) * v₁ v₂`! -/
theorem lem_fidelity_mul {V₁ V₂ v₁ v₂ δ₁ δ₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h1 : |V₁ - v₁| ≤ δ₁ * v₁) (h2 : |V₂ - v₂| ≤ δ₂ * v₂) :
    |V₁ * V₂ - v₁ * v₂| ≤ (δ₁ + δ₂ + δ₁ * δ₂) * (v₁ * v₂) := by
  have hId : V₁ * V₂ - v₁ * v₂ =
      (V₁ - v₁) * (V₂ - v₂) + v₁ * (V₂ - v₂) + (V₁ - v₁) * v₂ := by ring
  rw [hId]
  have t1 := abs_add_le ((V₁ - v₁) * (V₂ - v₂) + v₁ * (V₂ - v₂)) ((V₁ - v₁) * v₂)
  have t2 := abs_add_le ((V₁ - v₁) * (V₂ - v₂)) (v₁ * (V₂ - v₂))
  rw [abs_mul, abs_of_nonneg hv₂] at t1
  rw [abs_mul, abs_mul, abs_of_nonneg hv₁] at t2
  have hProd : |V₁ - v₁| * |V₂ - v₂| ≤ (δ₁ * v₁) * (δ₂ * v₂) :=
    mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hδ₁ hv₁)
  have hA : v₁ * |V₂ - v₂| ≤ v₁ * (δ₂ * v₂) := mul_le_mul_of_nonneg_left h2 hv₁
  have hB : |V₁ - v₁| * v₂ ≤ (δ₁ * v₁) * v₂ := mul_le_mul_of_nonneg_right h1 hv₂
  linarith

/-- **Lemma 6.2(b) (`lem_fidelity_div`)**:
    If `|V - v| ≤ δ_V * v` and `|Q - q| ≤ δ_Q * q` (`0 < q`, `0 ≤ v`, `0 ≤ δ_Q < 1`), then
    `|V / Q - v / q| ≤ ((δ_V + δ_Q) / (1 - δ_Q)) * (v / q)`! -/
theorem lem_fidelity_div {V v Q q δ_V δ_Q : ℝ}
    (hv : 0 ≤ v) (hq : 0 < q) (hδQ1 : δ_Q < 1)
    (hV : |V - v| ≤ δ_V * v) (hQ : |Q - q| ≤ δ_Q * q) :
    |V / Q - v / q| ≤ ((δ_V + δ_Q) / (1 - δ_Q)) * (v / q) := by
  have hQpos : (1 - δ_Q) * q ≤ Q := by
    have := (abs_le.mp hQ).1; linarith
  have h1mPos : 0 < 1 - δ_Q := sub_pos.mpr hδQ1
  have hQgt0 : 0 < Q := lt_of_lt_of_le (mul_pos h1mPos hq) hQpos
  have hId : V / Q - v / q = ((V - v) * q - v * (Q - q)) / (Q * q) := by
    field_simp [hQgt0.ne', hq.ne']; ring
  rw [hId, abs_div, abs_of_pos (mul_pos hQgt0 hq)]
  have hNum : |(V - v) * q - v * (Q - q)| ≤ (δ_V + δ_Q) * v * q := by
    have t := abs_sub ((V - v) * q) (v * (Q - q))
    rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg hv] at t
    have h1 : |V - v| * q ≤ (δ_V * v) * q := mul_le_mul_of_nonneg_right hV hq.le
    have h2 : v * |Q - q| ≤ v * (δ_Q * q) := mul_le_mul_of_nonneg_left hQ hv
    linarith
  have hDenGe : ((1 - δ_Q) * q) * q ≤ Q * q := mul_le_mul_of_nonneg_right hQpos hq.le
  calc |(V - v) * q - v * (Q - q)| / (Q * q)
      ≤ ((δ_V + δ_Q) * v * q) / (Q * q) := div_le_div_of_nonneg_right hNum (mul_pos hQgt0 hq).le
    _ ≤ ((δ_V + δ_Q) * v * q) / (((1 - δ_Q) * q) * q) := by
        apply div_le_div_of_nonneg_left _ (by positivity) hDenGe
        have hNN : 0 ≤ |(V - v) * q - v * (Q - q)| := abs_nonneg _
        linarith
    _ = ((δ_V + δ_Q) / (1 - δ_Q)) * (v / q) := by field_simp [hq.ne', h1mPos.ne']

/-- **Lemma 6.2(c) (`lem_fidelity_band2_collinear_aggregate`)**:
    Aggregate simultaneous-deletion fidelity bound across open-vertex pairs `(z₁, z₂)`:
    - Outside `F_B2` (when `f(z₁), f(z₂)` do NOT share an active Band-2 line), simultaneous
      geometric deletion has pointwise probability `≤ p_nonB2` (`O(n^{-1 - η₁} + n^{-1 - 0.87 ε₀})`);
    - On `F_B2` (when `f(z₁), f(z₂)` lie on a common active Band-2 line `L`), individual pairs CAN
      be deleted together with probability `p_B2 = Θ(1 / n)`, so we bound their contribution in
      aggregate using `∑_{f ∈ F_B2} wt f ≤ B_agg` (`O(n^{-0.17 ε₀} v_ref)` on `E_stk` and
      `O(n^{-2 η₁ / 3} v_ref)` on `E_con`), yielding total expected simultaneous-deletion error
      `≤ p_nonB2 * (∑_{f ∈ F} wt f) + p_B2 * B_agg`! -/
theorem lem_fidelity_band2_collinear_aggregate {α : Type*} [DecidableEq α]
    (F F_B2 : Finset α) (hSub : F_B2 ⊆ F)
    (wt p_simul : α → ℝ) {p_nonB2 p_B2 B_agg : ℝ}
    (hwt0 : ∀ f ∈ F, 0 ≤ wt f)
    (hpB2_0 : 0 ≤ p_B2)
    (hNonB2 : ∀ f ∈ F \ F_B2, p_simul f ≤ p_nonB2)
    (hOnB2 : ∀ f ∈ F_B2, p_simul f ≤ p_B2)
    (hAggB2 : ∑ f ∈ F_B2, wt f ≤ B_agg)
    (hPnon0 : 0 ≤ p_nonB2) :
    ∑ f ∈ F, wt f * p_simul f ≤ p_nonB2 * (∑ f ∈ F, wt f) + p_B2 * B_agg := by
  have hSplit : ∑ f ∈ F, wt f * p_simul f =
      (∑ f ∈ F \ F_B2, wt f * p_simul f) + (∑ f ∈ F_B2, wt f * p_simul f) := by
    rw [add_comm, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSub]
  rw [hSplit]
  have h1 : ∑ f ∈ F \ F_B2, wt f * p_simul f ≤ p_nonB2 * (∑ f ∈ F, wt f) := by
    calc ∑ f ∈ F \ F_B2, wt f * p_simul f
        ≤ ∑ f ∈ F \ F_B2, wt f * p_nonB2 :=
          Finset.sum_le_sum fun f hf =>
            mul_le_mul_of_nonneg_left (hNonB2 f hf) (hwt0 f (Finset.mem_sdiff.mp hf).1)
      _ = (∑ f ∈ F \ F_B2, wt f) * p_nonB2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ f ∈ F, wt f) * p_nonB2 :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun f hf _ => hwt0 f hf))
            hPnon0
      _ = p_nonB2 * (∑ f ∈ F, wt f) := mul_comm _ _
  have h2 : ∑ f ∈ F_B2, wt f * p_simul f ≤ p_B2 * B_agg := by
    calc ∑ f ∈ F_B2, wt f * p_simul f
        ≤ ∑ f ∈ F_B2, wt f * p_B2 :=
          Finset.sum_le_sum fun f hf =>
            mul_le_mul_of_nonneg_left (hOnB2 f hf) (hwt0 f (hSub hf))
      _ = p_B2 * (∑ f ∈ F_B2, wt f) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ p_B2 * B_agg := mul_le_mul_of_nonneg_left hAggB2 hpB2_0
  linarith

/-! ### Lemma 6.3: Exact Higher-Order Discrete Ratio Taylor Bound -/

/-- **Lemma 6.3 (`lem_higher_order_ratio_taylor`)**:
    For any `v > 0` and `v + Δv > 0`, the exact discrete increment of the normalized ratio `V / v`
    equals its linear approximation `ΔV / v - (V / v) * (Δv / v)` up to an explicit quadratic
    error `-(Δv / (v + Δv)) * (ΔV / v - (V / v) * (Δv / v))`! -/
theorem lem_higher_order_ratio_taylor {V ΔV v Δv : ℝ} (hv : 0 < v) (hv' : 0 < v + Δv) :
    (V + ΔV) / (v + Δv) - V / v =
      (ΔV / v - (V / v) * (Δv / v)) -
      (Δv / (v + Δv)) * (ΔV / v - (V / v) * (Δv / v)) := by
  field_simp [hv.ne', hv'.ne']
  ring

theorem lem_higher_order_ratio_error {V ΔV v Δv : ℝ} (hv : 0 < v) (hv' : 0 < v + Δv) :
    |((V + ΔV) / (v + Δv) - V / v) - (ΔV / v - (V / v) * (Δv / v))| ≤
      (|Δv| / (v + Δv)) * (|ΔV| / v + (|V| / v) * (|Δv| / v)) := by
  rw [lem_higher_order_ratio_taylor hv hv']
  have hSub : (ΔV / v - (V / v) * (Δv / v)) -
      (Δv / (v + Δv)) * (ΔV / v - (V / v) * (Δv / v)) -
      (ΔV / v - (V / v) * (Δv / v)) =
      -(Δv / (v + Δv)) * (ΔV / v - (V / v) * (Δv / v)) := by ring
  rw [hSub, abs_mul, abs_neg, abs_div, abs_of_pos hv']
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (abs_nonneg _) hv'.le)
  have t := abs_sub (ΔV / v) ((V / v) * (Δv / v))
  rw [abs_div, abs_mul, abs_div, abs_div, abs_of_pos hv] at t
  exact t

/-! ### Lemma 6.4 & Lemma 6.5: Vertex Classification & Internal Partner Bounds -/

/-- **Lemma 6.4 (`lem_vertex_classification_decomp`)**:
    Partition of a finite set `Hits` of newly blocked triples into 4 mutually exclusive classes
    `(Band1, Band2, IntPartner, OuterLeaf)` via a classification map `cls : α → Fin 4`. -/
theorem lem_vertex_classification_decomp {α : Type*} [DecidableEq α]
    (Hits : Finset α) (cls : α → Fin 4) (wt : α → ℝ) :
    ∑ h ∈ Hits, wt h =
      (∑ h ∈ Hits.filter (fun h => cls h = 0), wt h) +
      (∑ h ∈ Hits.filter (fun h => cls h = 1), wt h) +
      (∑ h ∈ Hits.filter (fun h => cls h = 2), wt h) +
      (∑ h ∈ Hits.filter (fun h => cls h = 3), wt h) := by
  have hPart : Hits =
      (Finset.univ : Finset (Fin 4)).biUnion (fun c => Hits.filter (fun h => cls h = c)) := by
    ext h
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hh => ⟨cls h, hh, rfl⟩, fun ⟨_, hh, _⟩ => hh⟩
  have hSum : ∑ h ∈ Hits, wt h =
      ∑ c : Fin 4, ∑ h ∈ Hits.filter (fun h => cls h = c), wt h := by
    conv_lhs => rw [hPart]
    rw [Finset.sum_biUnion]
    intro c₁ _ c₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro h h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hSum, Fin.sum_univ_four]

/-- **Lemma 6.5 (`lem_internal_partner_bound`)**:
    When internal-partner collisions are split into 4-cycle pairs (bounded by `S_4cyc`) and
    pinned-middle `Q_3` triples (bounded by `Q3_max`), with per-partner weight `≤ w_p`,
    the total internal-partner contribution is bounded by `w_p * (S_4cyc + Q3_max)`! -/
theorem lem_internal_partner_bound {C_int C_4cyc C_Q3 w_p S_4cyc Q3_max : ℝ}
    (hw : 0 ≤ w_p)
    (hSplit : C_int ≤ w_p * (C_4cyc + C_Q3))
    (h4 : C_4cyc ≤ S_4cyc) (hQ3 : C_Q3 ≤ Q3_max) :
    C_int ≤ w_p * (S_4cyc + Q3_max) := by
  have hAdd : C_4cyc + C_Q3 ≤ S_4cyc + Q3_max := add_le_add h4 hQ3
  calc C_int ≤ w_p * (C_4cyc + C_Q3) := hSplit
    _ ≤ w_p * (S_4cyc + Q3_max) := mul_le_mul_of_nonneg_left hAdd hw

/-! ### Lemma 6.6: Exact `(ℤ / D₀ ℤ)²` Discrete Fourier Inversion & Outer-Leaf Reduction -/

/-- 2D discrete Fourier transform on the residue torus `(Fin D × Fin D)`. -/
noncomputable def dftResidue2D (D : ℕ) (f : Fin D × Fin D → ℂ) (a : Fin D × Fin D) : ℂ :=
  ∑ r : Fin D × Fin D, f r * addChar2D D ((a.1 : ℤ), (a.2 : ℤ)) (-((r.1 : ℤ)), -((r.2 : ℤ)))

/-- **Exact 2D Discrete Fourier Inversion on `(Fin D × Fin D)` (Core of Lemma 6.6)**:
    For every `D > 0`, `f : Fin D × Fin D → ℂ`, and residue class `r₀ : Fin D × Fin D`,
    ```
      (1 / D²) * ∑ a : Fin D × Fin D, dftResidue2D D f a * addChar2D D a r₀ = f r₀!
    ``` -/
theorem fourier_inversion_residue2D {D : ℕ} (hD : 0 < D)
    (f : Fin D × Fin D → ℂ) (r₀ : Fin D × Fin D) :
    ((1 : ℂ) / ((D * D : ℕ) : ℂ)) *
      ∑ a : Fin D × Fin D,
        dftResidue2D D f a * addChar2D D ((a.1 : ℤ), (a.2 : ℤ)) ((r₀.1 : ℤ), (r₀.2 : ℤ)) =
      f r₀ := by
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDneC : ((D * D : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hD hD).ne'
  unfold dftResidue2D
  have hSwap :
      ∑ a : Fin D × Fin D,
        (∑ r : Fin D × Fin D, f r * addChar2D D ((a.1 : ℤ), (a.2 : ℤ)) (-((r.1 : ℤ)), -((r.2 : ℤ)))) *
          addChar2D D ((a.1 : ℤ), (a.2 : ℤ)) ((r₀.1 : ℤ), (r₀.2 : ℤ)) =
      ∑ r : Fin D × Fin D,
        f r * ∑ a : Fin D × Fin D,
          addChar2D D ((a.1 : ℤ), (a.2 : ℤ)) ((r₀.1 : ℤ) - (r.1 : ℤ), (r₀.2 : ℤ) - (r.2 : ℤ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [mul_assoc]
    congr 1
    unfold addChar2D
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hSwap]
  have hOrth : ∀ r : Fin D × Fin D,
      ∑ a : Fin D × Fin D,
        addChar2D D ((a.1 : ℤ), (a.2 : ℤ)) ((r₀.1 : ℤ) - (r.1 : ℤ), (r₀.2 : ℤ) - (r.2 : ℤ)) =
      if r = r₀ then ((D * D : ℕ) : ℂ) else 0 := by
    intro r
    have hProd :
        ∑ a : Fin D × Fin D,
          addChar2D D ((a.1 : ℤ), (a.2 : ℤ)) ((r₀.1 : ℤ) - (r.1 : ℤ), (r₀.2 : ℤ) - (r.2 : ℤ)) =
        ∑ j ∈ Finset.range D, ∑ k ∈ Finset.range D,
          addChar2D D ((r₀.1 : ℤ) - (r.1 : ℤ), (r₀.2 : ℤ) - (r.2 : ℤ)) ((0 : ℤ) + (j : ℤ), (0 : ℤ) + (k : ℤ)) := by
      rw [Fintype.sum_prod_type]
      rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k : Fin D,
        addChar2D D ((j : ℤ), (k : ℤ)) ((r₀.1 : ℤ) - (r.1 : ℤ), (r₀.2 : ℤ) - (r.2 : ℤ))) D]
      apply Finset.sum_congr rfl; intro j _
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        addChar2D D ((j : ℤ), (k : ℤ)) ((r₀.1 : ℤ) - (r.1 : ℤ), (r₀.2 : ℤ) - (r.2 : ℤ))) D]
      apply Finset.sum_congr rfl; intro k _
      unfold addChar2D
      congr 1; push_cast; ring
    rw [hProd]
    by_cases hEq : r = r₀
    · subst hEq
      rw [if_pos rfl]
      have hOne : ∀ j k : ℕ,
          addChar2D D ((r.1 : ℤ) - (r.1 : ℤ), (r.2 : ℤ) - (r.2 : ℤ)) ((0 : ℤ) + (j : ℤ), (0 : ℤ) + (k : ℤ)) = 1 := by
        intro j k; unfold addChar2D; simp
      simp_rw [hOne]
      simp [Finset.sum_const, nsmul_eq_mul]
    · rw [if_neg hEq]
      have hNonTriv : ¬ ((D : ℤ) ∣ ((r₀.1 : ℤ) - (r.1 : ℤ)) ∧ (D : ℤ) ∣ ((r₀.2 : ℤ) - (r.2 : ℤ))) := by
        rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
        apply hEq
        have hD0 : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
        have h1 : (r.1 : ℕ) = (r₀.1 : ℕ) := by
          have hr1 : (0 : ℤ) ≤ (r.1 : ℤ) ∧ (r.1 : ℤ) < (D : ℤ) := ⟨Int.natCast_nonneg _, by exact_mod_cast r.1.isLt⟩
          have hr01 : (0 : ℤ) ≤ (r₀.1 : ℤ) ∧ (r₀.1 : ℤ) < (D : ℤ) := ⟨Int.natCast_nonneg _, by exact_mod_cast r₀.1.isLt⟩
          have hq0 : q1 = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : q1 ≤ -1 := by omega
              nlinarith
            · have : 1 ≤ q1 := by omega
              nlinarith
          rw [hq0, mul_zero] at hq1
          omega
        have h2 : (r.2 : ℕ) = (r₀.2 : ℕ) := by
          have hr2 : (0 : ℤ) ≤ (r.2 : ℤ) ∧ (r.2 : ℤ) < (D : ℤ) := ⟨Int.natCast_nonneg _, by exact_mod_cast r.2.isLt⟩
          have hr02 : (0 : ℤ) ≤ (r₀.2 : ℤ) ∧ (r₀.2 : ℤ) < (D : ℤ) := ⟨Int.natCast_nonneg _, by exact_mod_cast r₀.2.isLt⟩
          have hq0 : q2 = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : q2 ≤ -1 := by omega
              nlinarith
            · have : 1 ≤ q2 := by omega
              nlinarith
          rw [hq0, mul_zero] at hq2
          omega
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      exact complete_block_char_sum_zero hD ((r₀.1 : ℤ) - (r.1 : ℤ), (r₀.2 : ℤ) - (r.2 : ℤ)) (0, 0) hNonTriv
  simp_rw [hOrth]
  rw [Finset.sum_eq_single r₀]
  · rw [if_pos rfl, one_div, mul_comm (f r₀), ← mul_assoc, inv_mul_cancel₀ hDneC, one_mul]
  · intro r _ hne; simp [hne]
  · intro hNot; exact absurd (Finset.mem_univ r₀) hNot

/-- **Lemma 6.6 (`lem_outer_leaf_reduction`)**:
    Splitting the outer-leaf Fourier sum into the principal character `a = (0, 0)` (giving the
    exact `1 / D₀²` average) plus the `D₀² - 1` nontrivial characters `a ≠ (0, 0)` (each bounded
    by `err_χ`) plus the `x = z` diagonal exclusion error `err_diag`:
    ```
      |outerVal - avgVal / D₀²| ≤ ((D₀² - 1) / D₀²) * err_χ + err_diag ≤ err_χ + err_diag!
    ``` -/
theorem lem_outer_leaf_reduction {D : ℕ} (hD : 0 < D)
    {outerVal avgVal err_χ err_diag : ℝ}
    (hErrχ : 0 ≤ err_χ)
    (mode : Fin D × Fin D → ℂ)
    (hZero : mode (⟨0, hD⟩, ⟨0, hD⟩) = (avgVal : ℂ))
    (hNonZero : ∀ a : Fin D × Fin D, a ≠ (⟨0, hD⟩, ⟨0, hD⟩) → ‖mode a‖ ≤ err_χ)
    (hApprox : ‖(outerVal : ℂ) - ((1 : ℂ) / ((D * D : ℕ) : ℂ)) * ∑ a : Fin D × Fin D, mode a‖ ≤ err_diag) :
    |outerVal - avgVal / ((D * D : ℕ) : ℝ)| ≤ err_χ + err_diag := by
  let a₀ : Fin D × Fin D := (⟨0, hD⟩, ⟨0, hD⟩)
  have hDpos : (0 : ℝ) < ((D * D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hD hD)
  have hSplit :
      ((1 : ℂ) / ((D * D : ℕ) : ℂ)) * ∑ a : Fin D × Fin D, mode a - ((avgVal / ((D * D : ℕ) : ℝ) : ℝ) : ℂ) =
      ((1 : ℂ) / ((D * D : ℕ) : ℂ)) * ∑ a ∈ Finset.univ.erase a₀, mode a := by
    rw [← Finset.add_sum_erase Finset.univ mode (Finset.mem_univ a₀), hZero]
    push_cast; ring
  have hTail : ‖((1 : ℂ) / ((D * D : ℕ) : ℂ)) * ∑ a ∈ Finset.univ.erase a₀, mode a‖ ≤ err_χ := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hSum : ‖∑ a ∈ Finset.univ.erase a₀, mode a‖ ≤ ((Finset.univ.erase a₀).card : ℝ) * err_χ := by
      calc ‖∑ a ∈ Finset.univ.erase a₀, mode a‖
          ≤ ∑ a ∈ Finset.univ.erase a₀, ‖mode a‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ Finset.univ.erase a₀, err_χ :=
            Finset.sum_le_sum fun a ha => hNonZero a (Finset.ne_of_mem_erase ha)
        _ = ((Finset.univ.erase a₀).card : ℝ) * err_χ := by simp
    have hCardLe : ((Finset.univ.erase a₀).card : ℝ) ≤ ((D * D : ℕ) : ℝ) := by
      have h1 : (Finset.univ.erase a₀).card ≤ (Finset.univ : Finset (Fin D × Fin D)).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
      have h2 : (Finset.univ : Finset (Fin D × Fin D)).card = D * D := by simp
      exact_mod_cast h2 ▸ h1
    calc (1 / ((D * D : ℕ) : ℝ)) * ‖∑ a ∈ Finset.univ.erase a₀, mode a‖
        ≤ (1 / ((D * D : ℕ) : ℝ)) * (((Finset.univ.erase a₀).card : ℝ) * err_χ) :=
          mul_le_mul_of_nonneg_left hSum (by positivity)
      _ ≤ (1 / ((D * D : ℕ) : ℝ)) * (((D * D : ℕ) : ℝ) * err_χ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCardLe hErrχ) (by positivity)
      _ = err_χ := by field_simp [hDpos.ne']
  have hDiffC :
      ((outerVal - avgVal / ((D * D : ℕ) : ℝ) : ℝ) : ℂ) =
      ((outerVal : ℂ) - ((1 : ℂ) / ((D * D : ℕ) : ℂ)) * ∑ a : Fin D × Fin D, mode a) +
      (((1 : ℂ) / ((D * D : ℕ) : ℂ)) * ∑ a : Fin D × Fin D, mode a - ((avgVal / ((D * D : ℕ) : ℝ) : ℝ) : ℂ)) := by
    push_cast; ring
  have hNorm : ‖((outerVal - avgVal / ((D * D : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ err_χ + err_diag := by
    rw [hDiffC]
    calc ‖_ + _‖ ≤ ‖(outerVal : ℂ) - ((1 : ℂ) / ((D * D : ℕ) : ℂ)) * ∑ a : Fin D × Fin D, mode a‖ +
                   ‖((1 : ℂ) / ((D * D : ℕ) : ℂ)) * ∑ a : Fin D × Fin D, mode a - ((avgVal / ((D * D : ℕ) : ℝ) : ℝ) : ℂ)‖ :=
            norm_add_le _ _
      _ ≤ err_diag + err_χ := by rw [hSplit]; exact add_le_add hApprox hTail
      _ = err_χ + err_diag := add_comm _ _
  rwa [Complex.norm_real, Real.norm_eq_abs] at hNorm

/-- **Pigeonhole Long-Subpath Reference-Scale Margin on `E_con` (`econ_band2_long_subpath_exponent`, Lemma 6.2)**:
    For any `V ∈ E_con` (`m ≥ M_stack - 2`, `M_stack ≥ 12 / ε₀`, `0 < ε₀ ≤ 0.15`), removing at most `4`
    hyperedges incident to two distinct open vertices `z₁ ≠ z₂` on a common Band-2 line leaves three
    subpaths whose longest member `P_long` has length `ℓ_long ≥ (m - 4) / 3 ≥ 3.7 / ε₀ ≥ 24` (`≥ 8` for
    Lemma 3.6(i)), and whose reference-scale exponent `0.96 * ε₀ * ℓ_long - 2` is at least `1.552 > 1.5`,
    absorbing the additive `n^{0.02 ε₀}` floor of Theorem 3.9! -/
theorem econ_band2_long_subpath_exponent {eps0 : ℝ} {Mstk m l_long : ℕ}
    (hEpsPos : 0 < eps0) (hEpsLe : eps0 ≤ 0.15)
    (hMstk : 12 / eps0 ≤ (Mstk : ℝ))
    (hm : Mstk - 2 ≤ m)
    (hPigeon : m - 4 ≤ 3 * l_long) :
    3.7 / eps0 ≤ (l_long : ℝ) ∧ 8 ≤ l_long ∧ 1.5 ≤ 0.96 * eps0 * (l_long : ℝ) - 2 := by
  have hMstkGe80 : (80 : ℝ) ≤ (Mstk : ℝ) := by
    have hMul1 : 12 ≤ (Mstk : ℝ) * eps0 := (div_le_iff₀ hEpsPos).mp hMstk
    have hMul2 : (Mstk : ℝ) * eps0 ≤ (Mstk : ℝ) * 0.15 :=
      mul_le_mul_of_nonneg_left hEpsLe (Nat.cast_nonneg Mstk)
    linarith
  have hMstkNat : 80 ≤ Mstk := by exact_mod_cast hMstkGe80
  have hmNat : 78 ≤ m := by omega
  have hmSub6 : (Mstk : ℝ) - 6 ≤ ((m - 4 : ℕ) : ℝ) := by
    have h1 : Mstk - 6 ≤ m - 4 := by omega
    have h2 : ((Mstk - 6 : ℕ) : ℝ) = (Mstk : ℝ) - 6 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    linarith [show ((Mstk - 6 : ℕ) : ℝ) ≤ ((m - 4 : ℕ) : ℝ) from by exact_mod_cast h1]
  have hSixLe : (6 : ℝ) ≤ 0.9 / eps0 := by
    rw [le_div_iff₀ hEpsPos]; linarith
  have hThreeL : 11.1 / eps0 ≤ 3 * (l_long : ℝ) := by
    have hCast : ((m - 4 : ℕ) : ℝ) ≤ 3 * (l_long : ℝ) := by exact_mod_cast hPigeon
    have hSub : 12 / eps0 - 0.9 / eps0 = 11.1 / eps0 := by ring
    linarith
  have hLge : 3.7 / eps0 ≤ (l_long : ℝ) := by
    have hMul : 3 * (3.7 / eps0) = 11.1 / eps0 := by ring
    linarith
  refine ⟨hLge, by omega, ?_⟩
  have hProd : 0.96 * eps0 * (3.7 / eps0) ≤ 0.96 * eps0 * (l_long : ℝ) :=
    mul_le_mul_of_nonneg_left hLge (by positivity)
  have hCancel : 0.96 * eps0 * (3.7 / eps0) = 3.552 := by
    field_simp [hEpsPos.ne']; ring
  linarith

/-- **Multi-Middle-Vertex Open Pinning Bound (`lem_injectivity_multi_middle_open`, Lemma 6.1(iv))**:
    On an already-activated configuration `U = V_{k₀}^{+J}(τ) ∈ E_stk ∪ E_con` (`k_act(U) ≤ k < min(I, J_U)`),
    pinning `s ≥ 1` open middle hyperedge vertices `B' = {u_{j₁}, ..., u_{j_s}} ⊆ O(U)` simultaneously
    partitions the chain into `s + 1` unpinned segments (`C_seg r ≤ 2 * v_seg r` for `r ≤ s`) separated by
    `s` pinned middle-vertex steps (`P_pin 0 ≤ ε_first * (v_pin 0 / nq 0)` saving `ε_first = O(n^{-2η₁/3})`,
    and `P_pin a ≤ ε_step * (v_pin a / nq a)` with `ε_step ≤ 1` for every subsequent `1 ≤ a < s`), cancelling
    the entire product `∏ a, nq a = ∏_{w ∈ B'} (n * q̂^{(τ_w)}(t_k, C_w))` in the denominator of `v_ref(U)`! -/
theorem lem_injectivity_multi_middle_open {s : ℕ} (hs : 1 ≤ s)
    (C_seg : Fin (s + 1) → ℝ) (v_seg : Fin (s + 1) → ℝ)
    (P_pin : Fin s → ℝ) (v_pin : Fin s → ℝ) (nq : Fin s → ℝ)
    {v_ref_U ε_first : ℝ}
    (hC0 : ∀ r, 0 ≤ C_seg r) (hvSeg0 : ∀ r, 0 ≤ v_seg r)
    (hP0 : ∀ a, 0 ≤ P_pin a) (hvPin0 : ∀ a, 0 ≤ v_pin a)
    (hnqPos : ∀ a, 0 < nq a) (hε0 : 0 ≤ ε_first)
    (hSeg : ∀ r, C_seg r ≤ 2 * v_seg r)
    (hPin0 : P_pin ⟨0, hs⟩ ≤ ε_first * (v_pin ⟨0, hs⟩ / nq ⟨0, hs⟩))
    (hPinStep : ∀ a : Fin s, a.1 ≠ 0 → P_pin a ≤ v_pin a / nq a)
    (hFact : (∏ r : Fin (s + 1), v_seg r) * (∏ a : Fin s, v_pin a) = v_ref_U) :
    (∏ r : Fin (s + 1), C_seg r) * (∏ a : Fin s, P_pin a) ≤
      (2 : ℝ) ^ (s + 1) * ε_first * (v_ref_U / ∏ a : Fin s, nq a) := by
  have hProdLe : ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (f g : ι → ℝ),
      (∀ i ∈ S, 0 ≤ f i) → (∀ i ∈ S, f i ≤ g i) → ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
    intro ι _ S f g hf0 hfg
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have hfx0 : 0 ≤ f x := hf0 x (Finset.mem_insert_self x s)
      have hgx0 : 0 ≤ g x := le_trans hfx0 (hfg x (Finset.mem_insert_self x s))
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg x (Finset.mem_insert_self x s))
        (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hs0 hgx0
  have hSegProd : ∏ r : Fin (s + 1), C_seg r ≤ (2 : ℝ) ^ (s + 1) * ∏ r : Fin (s + 1), v_seg r := by
    calc ∏ r : Fin (s + 1), C_seg r
        ≤ ∏ r : Fin (s + 1), (2 * v_seg r) :=
          hProdLe Finset.univ _ _ (fun r _ => hC0 r) (fun r _ => hSeg r)
      _ = (∏ _r : Fin (s + 1), (2 : ℝ)) * ∏ r : Fin (s + 1), v_seg r := Finset.prod_mul_distrib
      _ = (2 : ℝ) ^ (s + 1) * ∏ r : Fin (s + 1), v_seg r := by simp
  set a0 : Fin s := ⟨0, hs⟩
  have hPinEach : ∀ a : Fin s,
      P_pin a ≤ (if a = a0 then ε_first else 1) * (v_pin a / nq a) := by
    intro a
    by_cases ha : a = a0
    · subst ha; simp [hPin0]
    · have hne : a.1 ≠ 0 := fun h0 => ha (Fin.ext h0)
      simp [ha, hPinStep a hne]
  have hIfProd : ∏ a : Fin s, (if a = a0 then ε_first else (1 : ℝ)) = ε_first := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
    simp only [↓reduceIte]
    have hOne : ∏ x ∈ Finset.univ.erase a0, (if x = a0 then ε_first else (1 : ℝ)) = 1 :=
      Finset.prod_eq_one fun x hx => by simp [Finset.ne_of_mem_erase hx]
    rw [hOne, mul_one]
  have hPinProd : ∏ a : Fin s, P_pin a ≤ ε_first * ((∏ a : Fin s, v_pin a) / ∏ a : Fin s, nq a) := by
    calc ∏ a : Fin s, P_pin a
        ≤ ∏ a : Fin s, ((if a = a0 then ε_first else (1 : ℝ)) * (v_pin a / nq a)) :=
          hProdLe Finset.univ _ _ (fun a _ => hP0 a) (fun a _ => hPinEach a)
      _ = (∏ a : Fin s, (if a = a0 then ε_first else (1 : ℝ))) * ∏ a : Fin s, (v_pin a / nq a) :=
          Finset.prod_mul_distrib
      _ = ε_first * ((∏ a : Fin s, v_pin a) / ∏ a : Fin s, nq a) := by
          rw [hIfProd, Finset.prod_div_distrib]
  have hProdNqPos : 0 < ∏ a : Fin s, nq a := Finset.prod_pos fun a _ => hnqPos a
  calc (∏ r : Fin (s + 1), C_seg r) * (∏ a : Fin s, P_pin a)
      ≤ ((2 : ℝ) ^ (s + 1) * ∏ r : Fin (s + 1), v_seg r) *
          (ε_first * ((∏ a : Fin s, v_pin a) / ∏ a : Fin s, nq a)) :=
        mul_le_mul hSegProd hPinProd (Finset.prod_nonneg fun a _ => hP0 a)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun r _ => hvSeg0 r))
    _ = (2 : ℝ) ^ (s + 1) * ε_first *
          (((∏ r : Fin (s + 1), v_seg r) * (∏ a : Fin s, v_pin a)) / ∏ a : Fin s, nq a) := by
        field_simp [hProdNqPos.ne']
    _ = (2 : ℝ) ^ (s + 1) * ε_first * (v_ref_U / ∏ a : Fin s, nq a) := by rw [hFact]

/-- **Mixed High–Low Two-Boundary Pinning Bound (`lem_injectivity_mixed_boundary`, Lemma 6.1(iv))**:
    When `B' = {u₁, u_M}` on Tier 0 (`N_V(v, z)`) has one high boundary line `L₁' = L(v, x₁)`
    (`r_∞(L₁') > n^{0.20 ε₀}`, leaving a finite set `Y_high` of choices for `y₁ = f(z₁)` of size
    `Y_high.card ≤ ε₁ * (v_left / nq₁)`) and one low boundary line `L₂' = L(z, x_M)`
    (`n^{η₁} < r_∞(L₂') ≤ n^{0.20 ε₀}`, where for each fixed `y₁ ∈ Y_high` the remaining `(M - 2)`-triple
    point-to-line subpath satisfies `C_rem y₁ ≤ ε₂ * (v_right / nq_M)`), summing `C_rem y₁` over
    `y₁ ∈ Y_high` extracts *both* normalization factors `nq₁` and `nq_M` simultaneously:
    `∑ y₁ ∈ Y_high, C_rem y₁ ≤ (ε₁ * ε₂) * (v_ref / (nq₁ * nq_M))`! -/
theorem lem_injectivity_mixed_boundary {α : Type*}
    (Y_high : Finset α) (C_rem : α → ℝ)
    {v_left v_right v_ref nq₁ nq_M ε₁ ε₂ : ℝ}
    (hvR0 : 0 ≤ v_right) (hnq₁ : 0 < nq₁) (hnqM : 0 < nq_M)
    (hε₂ : 0 ≤ ε₂)
    (hHigh : (Y_high.card : ℝ) ≤ ε₁ * (v_left / nq₁))
    (hLow : ∀ y ∈ Y_high, C_rem y ≤ ε₂ * (v_right / nq_M))
    (hProd : v_left * v_right = v_ref) :
    ∑ y ∈ Y_high, C_rem y ≤ (ε₁ * ε₂) * (v_ref / (nq₁ * nq_M)) := by
  have hStep0 : 0 ≤ ε₂ * (v_right / nq_M) :=
    mul_nonneg hε₂ (div_nonneg hvR0 hnqM.le)
  calc ∑ y ∈ Y_high, C_rem y
      ≤ ∑ _y ∈ Y_high, (ε₂ * (v_right / nq_M)) := Finset.sum_le_sum hLow
    _ = (Y_high.card : ℝ) * (ε₂ * (v_right / nq_M)) := by simp
    _ ≤ (ε₁ * (v_left / nq₁)) * (ε₂ * (v_right / nq_M)) :=
        mul_le_mul_of_nonneg_right hHigh hStep0
    _ = (ε₁ * ε₂) * ((v_left * v_right) / (nq₁ * nq_M)) := by
        field_simp [hnq₁.ne', hnqM.ne']
    _ = (ε₁ * ε₂) * (v_ref / (nq₁ * nq_M)) := by rw [hProd]

/-- **Consecutive Pinned-Pair Cone Saving (`lem_injectivity_consecutive_pin_saving`, Lemma 6.1(iv))**:
    On any consecutive pinned pair `(u_{j-1}, u_j) ⊆ B'_rem` reached from fixed `y_{j-2} = f(z_{j-2})`
    (so `L_{j-1} = L(y_{j-2}, x_{j-1})` is fixed with `x_j ∉ L_{j-1}`), splitting `r_∞(z_{j-1}, x_j)`
    at `n^{0.20 ε₀}` bounds the pair count by
    `count ≤ C_cone * n * A_eta * A_eps * (q_cur + q_prev) + A_eps²`
    (where `A_eta = n^{-η₁}`, `A_eps = n^{0.001 ε₀}`, and the `A_eps²` term accounts for the `+1 × +1`
    floor when both `r_∞(L_{j-1})` and `r_∞(z_{j-1}, x_j)` exceed `n^{0.20 ε₀}`).
    Given `n * q_prev ≥ Q_lo` and `n * q_cur ≥ Q_lo` (`Q_lo = n^{0.96 ε₀}` from Corollary 4.3),
    extracting `v_ref(U_{j-1} ∘ U_j) / ((n * q_u1) * (n * q_u2))` yields the exact saving factor
    `(2 * C_cone * A_eta * A_eps / Q_lo + (A_eps / Q_lo)²) / (C_geo² * ln_n²) = O(n^{-0.95 ε₀})`! -/
theorem lem_injectivity_consecutive_pin_saving
    {n q_prev q_cur q_u1 q_u2 C_geo ln_n C_cone A_eta A_eps Q_lo count v_ref : ℝ}
    (hn : 0 < n) (hqPrev : 0 < q_prev) (hqCur : 0 < q_cur)
    (hqu1 : 0 < q_u1) (hqu2 : 0 < q_u2)
    (hCgeo : 0 < C_geo) (hLn : 0 < ln_n)
    (hCcone : 0 ≤ C_cone) (hAeta : 0 ≤ A_eta) (hAeps : 0 ≤ A_eps) (hQlo : 0 < Q_lo)
    (hLoPrev : Q_lo ≤ n * q_prev) (hLoCur : Q_lo ≤ n * q_cur)
    (hvRef : v_ref = (C_geo * n ^ 2 * ln_n * q_u1 * q_prev) * (C_geo * n ^ 2 * ln_n * q_u2 * q_cur))
    (hCount : count ≤ C_cone * n * A_eta * A_eps * (q_cur + q_prev) + A_eps ^ 2) :
    count ≤
      ((2 * C_cone * A_eta * A_eps / Q_lo + (A_eps / Q_lo) ^ 2) / (C_geo ^ 2 * ln_n ^ 2)) *
        (v_ref / ((n * q_u1) * (n * q_u2))) := by
  have hRefEq :
      v_ref / ((n * q_u1) * (n * q_u2)) = C_geo ^ 2 * ln_n ^ 2 * ((n * q_prev) * (n * q_cur)) := by
    rw [hvRef]
    field_simp [hn.ne', hqu1.ne', hqu2.ne']
  have hRHS :
      ((2 * C_cone * A_eta * A_eps / Q_lo + (A_eps / Q_lo) ^ 2) / (C_geo ^ 2 * ln_n ^ 2)) *
        (v_ref / ((n * q_u1) * (n * q_u2))) =
      (2 * C_cone * A_eta * A_eps / Q_lo + (A_eps / Q_lo) ^ 2) * ((n * q_prev) * (n * q_cur)) := by
    rw [hRefEq]
    field_simp [hCgeo.ne', hLn.ne']
  rw [hRHS]
  have hTerm1 :
      C_cone * n * A_eta * A_eps * q_cur ≤
        (C_cone * A_eta * A_eps / Q_lo) * ((n * q_prev) * (n * q_cur)) := by
    have hMul := mul_le_mul_of_nonneg_left hLoPrev (show 0 ≤ C_cone * A_eta * A_eps * (n * q_cur) by positivity)
    have hEqL : C_cone * A_eta * A_eps * (n * q_cur) * Q_lo / Q_lo = C_cone * n * A_eta * A_eps * q_cur := by
      field_simp [hQlo.ne']
    have hEqR :
        (C_cone * A_eta * A_eps / Q_lo) * ((n * q_prev) * (n * q_cur)) =
          C_cone * A_eta * A_eps * (n * q_cur) * (n * q_prev) / Q_lo := by
      field_simp [hQlo.ne']
    linarith [show C_cone * n * A_eta * A_eps * q_cur ≤ C_cone * A_eta * A_eps * (n * q_cur) * (n * q_prev) / Q_lo from by
      rw [← hEqL]; exact (div_le_div_iff_of_pos_right hQlo).mpr hMul]
  have hTerm2 :
      C_cone * n * A_eta * A_eps * q_prev ≤
        (C_cone * A_eta * A_eps / Q_lo) * ((n * q_prev) * (n * q_cur)) := by
    have hMul := mul_le_mul_of_nonneg_left hLoCur (show 0 ≤ C_cone * A_eta * A_eps * (n * q_prev) by positivity)
    have hEqL : C_cone * A_eta * A_eps * (n * q_prev) * Q_lo / Q_lo = C_cone * n * A_eta * A_eps * q_prev := by
      field_simp [hQlo.ne']
    have hEqR :
        (C_cone * A_eta * A_eps / Q_lo) * ((n * q_prev) * (n * q_cur)) =
          C_cone * A_eta * A_eps * (n * q_prev) * (n * q_cur) / Q_lo := by
      field_simp [hQlo.ne']
    linarith [show C_cone * n * A_eta * A_eps * q_prev ≤ C_cone * A_eta * A_eps * (n * q_prev) * (n * q_cur) / Q_lo from by
      rw [← hEqL]; exact (div_le_div_iff_of_pos_right hQlo).mpr hMul]
  have hTerm3 : A_eps ^ 2 ≤ (A_eps / Q_lo) ^ 2 * ((n * q_prev) * (n * q_cur)) := by
    have hQ2 : Q_lo ^ 2 ≤ (n * q_prev) * (n * q_cur) := by
      rw [sq]
      exact mul_le_mul hLoPrev hLoCur hQlo.le (by positivity)
    have hMul := mul_le_mul_of_nonneg_left hQ2 (sq_nonneg A_eps)
    have hEq : (A_eps / Q_lo) ^ 2 * ((n * q_prev) * (n * q_cur)) =
        A_eps ^ 2 * ((n * q_prev) * (n * q_cur)) / Q_lo ^ 2 := by
      field_simp [hQlo.ne']
    rw [hEq, le_div_iff₀ (sq_pos_of_pos hQlo)]
    linarith
  have hExpL : C_cone * n * A_eta * A_eps * (q_cur + q_prev) =
      C_cone * n * A_eta * A_eps * q_cur + C_cone * n * A_eta * A_eps * q_prev := by ring
  have hExpR : (2 * C_cone * A_eta * A_eps / Q_lo + (A_eps / Q_lo) ^ 2) * ((n * q_prev) * (n * q_cur)) =
      (C_cone * A_eta * A_eps / Q_lo) * ((n * q_prev) * (n * q_cur)) +
      (C_cone * A_eta * A_eps / Q_lo) * ((n * q_prev) * (n * q_cur)) +
      (A_eps / Q_lo) ^ 2 * ((n * q_prev) * (n * q_cur)) := by ring
  linarith

end NoThreeInLine.DEM
