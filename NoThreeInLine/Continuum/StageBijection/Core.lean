import NoThreeInLine.Continuum.PureDirCapCore

/-! Core pure-kernel helper lemmas for exact 594-stage sparse-to-grid representation equivalence. -/

namespace NoThreeInLine.Continuum

open scoped BigOperators

/-- Strictly-increasing check for a list of flat cell indices `flat = u * 400 + v`. -/
def isStrictIncNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictIncNat (b :: rest)

lemma isStrictIncNat_lt_all : ∀ (a : ℕ) (l : List ℕ), isStrictIncNat (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hx => by cases hx
  | a, b :: rest, h, x, hx => by
    simp only [isStrictIncNat, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 (isStrictIncNat_lt_all b rest h.2 x hmem)

lemma nodup_of_isStrictIncNat : ∀ (l : List ℕ), isStrictIncNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    refine List.nodup_cons.mpr ⟨fun hmem => lt_irrefl a (isStrictIncNat_lt_all a rest h a hmem), ?_⟩
    cases rest with
    | nil => exact List.nodup_nil
    | cons b bs =>
      simp only [isStrictIncNat, Bool.and_eq_true] at h
      exact nodup_of_isStrictIncNat (b :: bs) h.2

/-- Exact Phase-2 grid sum for 0-based stage `s` directly over `certStageGrid` and `certValGrid`. -/
def certStageGridSum (s : ℕ) : ℕ :=
  ∑ u ∈ Finset.range 400, ∑ v ∈ Finset.range 400,
    if 150 ≤ u ∧ gridTreeGet certStageGrid u v = s + 1 then gridTreeGet certValGrid u v else 0

/-- Pure-kernel validator checking that a strictly-increasing flat-index list `flats`
    consists entirely of Phase-2 cells belonging to stage `s + 1`, with total value `= certStageMass s`. -/
def checkStageListValid (s : ℕ) (flats : List ℕ) : Bool :=
  isStrictIncNat flats &&
  flats.all (fun flat => decide (60000 ≤ flat ∧ flat < 160000 ∧ gridTreeGet certStageGrid (flat / 400) (flat % 400) = s + 1)) &&
  decide ((flats.foldl (fun acc flat => acc + gridTreeGet certValGrid (flat / 400) (flat % 400)) 0) = certStageMass s)

private lemma foldl_add_eq_sum (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_eq_sum f xs]
    omega

private lemma sum_map_le_finset_sum {α : Type*} [DecidableEq α] (g : α → ℕ) :
    ∀ (T : Finset α) (l : List α), l.Nodup → (∀ x ∈ l, x ∈ T) → (l.map g).sum ≤ ∑ x ∈ T, g x
  | _, [], _, _ => Nat.zero_le _
  | T, a :: as, hNd, hSub => by
    rw [List.nodup_cons] at hNd
    have ha : a ∈ T := hSub a List.mem_cons_self
    have hRest : (as.map g).sum ≤ ∑ x ∈ T.erase a, g x :=
      sum_map_le_finset_sum g (T.erase a) as hNd.2 fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hNd.1 (h ▸ hx), hSub x (List.mem_cons_of_mem a hx)⟩
    rw [List.map_cons, List.sum_cons, ← Finset.add_sum_erase T g ha]
    exact Nat.add_le_add_left hRest (g a)

/-- Polymorphic soundness helper keeping concrete `certStageGrid` / `certValGrid` and `M` abstract! -/
private theorem stageMass_le_gridSum_gen (M y0 : ℕ) (hM : 0 < M) (stageG valG : Vec8 (Vec8 ℕ))
    {s target : ℕ} {flats : List ℕ}
    (h : (isStrictIncNat flats &&
      flats.all (fun flat => decide (y0 * M ≤ flat ∧ flat < M * M ∧ gridTreeGet stageG (flat / M) (flat % M) = s + 1)) &&
      decide ((flats.foldl (fun acc flat => acc + gridTreeGet valG (flat / M) (flat % M)) 0) = target)) = true) :
    target ≤ ∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M,
      if y0 ≤ u ∧ gridTreeGet stageG u v = s + 1 then gridTreeGet valG u v else 0 := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hInc, hAll⟩, hSumEq⟩
  have hNodup : flats.Nodup := nodup_of_isStrictIncNat flats hInc
  rw [foldl_add_eq_sum, zero_add] at hSumEq
  rw [← hSumEq]
  let f : ℕ → ℕ × ℕ := fun flat => (flat / M, flat % M)
  let g : ℕ × ℕ → ℕ := fun uv =>
    if y0 ≤ uv.1 ∧ gridTreeGet stageG uv.1 uv.2 = s + 1 then gridTreeGet valG uv.1 uv.2 else 0
  have hInj : Function.Injective f := by
    intro a b hab
    have h1 : a / M = b / M := congrArg Prod.fst hab
    have h2 : a % M = b % M := congrArg Prod.snd hab
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    rw [← ha, ← hb, h1, h2]
  have h1 : (flats.map fun flat => gridTreeGet valG (flat / M) (flat % M)).sum =
      ((flats.map f).map g).sum := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro flat hf
    have hProps := hAll flat hf
    dsimp only [Function.comp, f, g]
    have hu : y0 ≤ flat / M := (Nat.le_div_iff_mul_le hM).mpr hProps.1
    rw [if_pos ⟨hu, hProps.2.2⟩]
  rw [h1, ← Finset.sum_product']
  apply sum_map_le_finset_sum g (Finset.range M ×ˢ Finset.range M) (flats.map f) (hNodup.map hInj)
  intro uv huv
  refine Exists.elim (List.mem_map.mp huv) fun flat hFlat => ?_
  rw [← hFlat.2]
  dsimp only [f]
  have hProps := hAll flat hFlat.1
  have huLt : flat / M < M := (Nat.div_lt_iff_lt_mul hM).mpr hProps.2.1
  have hvLt : flat % M < M := Nat.mod_lt flat hM
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr huLt, Finset.mem_range.mpr hvLt⟩

/-- Soundness: if `checkStageListValid s flats = true`, then `certStageMass s ≤ certStageGridSum s`! -/
theorem certStageMass_le_gridSum_of_list {s : ℕ} {flats : List ℕ}
    (h : checkStageListValid s flats = true) :
    certStageMass s ≤ certStageGridSum s :=
  stageMass_le_gridSum_gen 400 150 (by decide) certStageGrid certValGrid h

/-- Check a batch of `(s, flats)` pairs in one `rfl`! -/
def checkStageBatch : List (ℕ × List ℕ) → Bool
  | [] => true
  | (s, flats) :: rest => checkStageListValid s flats && checkStageBatch rest

lemma checkStageBatch_sound : ∀ (batch : List (ℕ × List ℕ)),
    checkStageBatch batch = true → ∀ p ∈ batch, certStageMass p.1 ≤ certStageGridSum p.1
  | [], _, _, hp => by cases hp
  | (s, flats) :: rest, h, p, hp => by
    simp only [checkStageBatch, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact certStageMass_le_gridSum_of_list h.1
    · exact checkStageBatch_sound rest h.2 p hmem

end NoThreeInLine.Continuum
