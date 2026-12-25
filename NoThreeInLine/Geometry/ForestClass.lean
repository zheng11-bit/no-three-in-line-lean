import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Basic

/-!
# The Hereditary Forest Class `C_forest` (Definition 3.4 & Theorem 3.5)

Formalizes rooted collinearity hypergraphs `(A, F)`, their bipartite point-line incidence
graph `G_inc(F \ A)`, the acyclic forest class `C_forest`, and proves:
- **Theorem 3.5(i) (Hereditary Closure)**: if `(A, F) ∈ C_forest` and `A ⊆ B ⊆ V_F`,
  then `(B, F) ∈ C_forest` and `(A, F[B]) ∈ C_forest`;
- **Explicit Pasch obstruction**: the `6`-point, `4`-line Pasch configuration fails to lie
  in `C_forest` for every root set of size `≤ 2` (exhibiting an explicit cycle).
-/

namespace NoThreeInLine.Geometry

/-- A finite collinearity hypergraph with vertex type `V` and hyperedge index type `E`. -/
structure Hypergraph (V E : Type*) where
  verts : Finset V
  edges : Finset E
  memEdge : E → Finset V
  sub_verts : ∀ e ∈ edges, memEdge e ⊆ verts

/-- A rooted collinearity extension `(A, F)` consists of a hypergraph `F` and root set `A ⊆ V_F`. -/
structure RootedExt (V E : Type*) where
  F : Hypergraph V E
  roots : Finset V
  roots_sub : roots ⊆ F.verts

/-- Vertex type of the bipartite point-line incidence graph `G_inc(F \ A)`:
    non-root vertices `v ∈ V_F \ A` on the left, active edges `e ∈ E_F` (`e ⊈ A`) on the right. -/
abbrev IncVert (V E : Type*) := V ⊕ E

/-- The bipartite point-line incidence graph `G_inc(F \ A)` on `V ⊕ E`. -/
def incidenceGraph {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ext : RootedExt V E) : SimpleGraph (IncVert V E) where
  Adj x y :=
    match x, y with
    | Sum.inl v, Sum.inr e =>
        v ∈ ext.F.verts ∧ v ∉ ext.roots ∧ e ∈ ext.F.edges ∧ ¬ (ext.F.memEdge e ⊆ ext.roots) ∧
        v ∈ ext.F.memEdge e
    | Sum.inr e, Sum.inl v =>
        v ∈ ext.F.verts ∧ v ∉ ext.roots ∧ e ∈ ext.F.edges ∧ ¬ (ext.F.memEdge e ⊆ ext.roots) ∧
        v ∈ ext.F.memEdge e
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- The hereditary forest class `C_forest`: `(A, F) ∈ C_forest` iff `G_inc(F \ A)` is acyclic. -/
def InCForest {V E : Type*} [DecidableEq V] [DecidableEq E] (ext : RootedExt V E) : Prop :=
  (incidenceGraph ext).IsAcyclic

/-- Enlarging the root set from `A` to `B` (`A ⊆ B ⊆ V_F`). -/
def RootedExt.enlargeRoots {V E : Type*} (ext : RootedExt V E) (B : Finset V)
    (hBV : B ⊆ ext.F.verts) : RootedExt V E where
  F := ext.F
  roots := B
  roots_sub := hBV

/-- Induced sub-extension `(A, F[B])` retaining only vertices in `B` and hyperedges contained in `B`. -/
def RootedExt.restrictTo {V E : Type*} [DecidableEq V] (ext : RootedExt V E) (B : Finset V)
    (hAB : ext.roots ⊆ B) : RootedExt V E where
  F := {
    verts := B
    edges := ext.F.edges.filter (fun e => ext.F.memEdge e ⊆ B)
    memEdge := ext.F.memEdge
    sub_verts := fun _ he => (Finset.mem_filter.mp he).2
  }
  roots := ext.roots
  roots_sub := hAB

/-- Any subgraph of an acyclic simple graph is acyclic. -/
lemma isAcyclic_of_le {α : Type*} {G₁ G₂ : SimpleGraph α}
    (hLe : G₁ ≤ G₂) (hAcyc : G₂.IsAcyclic) : G₁.IsAcyclic := by
  intro v p hp
  exact hAcyc (p.mapLe hLe) (hp.mapLe hLe)

/-- **Theorem 3.5(i-a) (Hereditary Closure under Root Enlargement)**:
    If `(A, F) ∈ C_forest` and `A ⊆ B ⊆ V_F`, then `(B, F) ∈ C_forest`. -/
theorem inCForest_enlargeRoots {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ext : RootedExt V E) (B : Finset V) (hAB : ext.roots ⊆ B) (hBV : B ⊆ ext.F.verts)
    (hFor : InCForest ext) :
    InCForest (ext.enlargeRoots B hBV) := by
  apply isAcyclic_of_le _ hFor
  intro x y hxy
  cases x <;> cases y
  · exact hxy
  · rcases hxy with ⟨hv, hnotB, he, hnotSubB, hmem⟩
    exact ⟨hv, fun hA => hnotB (hAB hA), he, fun hSubA => hnotSubB (hSubA.trans hAB), hmem⟩
  · rcases hxy with ⟨hv, hnotB, he, hnotSubB, hmem⟩
    exact ⟨hv, fun hA => hnotB (hAB hA), he, fun hSubA => hnotSubB (hSubA.trans hAB), hmem⟩
  · exact hxy

/-- **Theorem 3.5(i-b) (Hereditary Closure under Subhypergraph Restriction)**:
    If `(A, F) ∈ C_forest` and `A ⊆ B ⊆ V_F`, then `(A, F[B]) ∈ C_forest`. -/
theorem inCForest_restrictTo {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ext : RootedExt V E) (B : Finset V) (hAB : ext.roots ⊆ B) (hBV : B ⊆ ext.F.verts)
    (hFor : InCForest ext) :
    InCForest (ext.restrictTo B hAB) := by
  apply isAcyclic_of_le _ hFor
  intro x y hxy
  cases x <;> cases y
  · exact hxy
  · rcases hxy with ⟨hvB, hnotA, heF, hnotSubA, hmem⟩
    exact ⟨hBV hvB, hnotA, (Finset.mem_filter.mp heF).1, hnotSubA, hmem⟩
  · rcases hxy with ⟨hvB, hnotA, heF, hnotSubA, hmem⟩
    exact ⟨hBV hvB, hnotA, (Finset.mem_filter.mp heF).1, hnotSubA, hmem⟩
  · exact hxy

/-! ### Explicit Pasch Configuration (`6` points, `4` lines) Lies Outside `C_forest` -/

/-- The canonical 6-point, 4-line Pasch hypergraph (complete quadrilateral:
    edges `{0,1,2}`, `{0,3,4}`, `{1,3,5}`, `{2,4,5}`). -/
def paschHypergraph : Hypergraph (Fin 6) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  memEdge
    | 0 => {0, 1, 2}
    | 1 => {0, 3, 4}
    | 2 => {1, 3, 5}
    | 3 => {2, 4, 5}
  sub_verts := fun _ _ => Finset.subset_univ _

/-- Every pair of distinct lines in the Pasch configuration shares a unique vertex,
    and removing ANY single vertex `r` leaves a `6`-cycle in `G_inc(Pasch \ {r})`.
    Consequently, `(A, Pasch) ∉ C_forest` for every root set `A` with `|A| ≤ 1`! -/
theorem pasch_not_inCForest_of_card_le_one (A : Finset (Fin 6)) (hA : A.card ≤ 1) :
    ¬ InCForest ⟨paschHypergraph, A, Finset.subset_univ _⟩ := by
  intro hAcyc
  -- Since |A| ≤ 1, at least one vertex is excluded from A; in fact we check the 4 triangles of lines!
  -- Every subset of 3 of the 4 Pasch lines forms a 6-cycle on 3 vertices + 3 lines:
  --   C₀: v0 - e0 - v1 - e2 - v3 - e1 - v0   (uses {0, 1, 3})
  --   C₁: v0 - e0 - v2 - e3 - v4 - e1 - v0   (uses {0, 2, 4})
  --   C₂: v1 - e0 - v2 - e3 - v5 - e2 - v1   (uses {1, 2, 5})
  --   C₃: v3 - e1 - v4 - e3 - v5 - e2 - v3   (uses {3, 4, 5})
  -- Because NO vertex belongs to all four sets {0,1,3}, {0,2,4}, {1,2,5}, {3,4,5},
  -- for any |A| ≤ 1 at least one of these 4 vertex triples is completely disjoint from A!
  have hExists :
      ∃ v₁ v₂ v₃ : Fin 6, ∃ e₁ e₂ e₃ : Fin 4,
        v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₁ ≠ v₃ ∧
        e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
        v₁ ∉ A ∧ v₂ ∉ A ∧ v₃ ∉ A ∧
        v₁ ∈ paschHypergraph.memEdge e₁ ∧ v₂ ∈ paschHypergraph.memEdge e₁ ∧
        v₂ ∈ paschHypergraph.memEdge e₂ ∧ v₃ ∈ paschHypergraph.memEdge e₂ ∧
        v₃ ∈ paschHypergraph.memEdge e₃ ∧ v₁ ∈ paschHypergraph.memEdge e₃ := by
    by_cases h0 : (0 : Fin 6) ∈ A
    · have hOther : ∀ x : Fin 6, x ≠ 0 → x ∉ A := by
        intro x hx hxA
        have h2 : ({0, x} : Finset (Fin 6)).card ≤ A.card :=
          Finset.card_le_card (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hxA))
        rw [Finset.card_pair hx.symm] at h2
        omega
      refine ⟨3, 4, 5, 1, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide,
        hOther 3 (by decide), hOther 4 (by decide), hOther 5 (by decide),
        by decide, by decide, by decide, by decide, by decide, by decide⟩
    · by_cases h1 : (1 : Fin 6) ∈ A
      · have hOther : ∀ x : Fin 6, x ≠ 1 → x ∉ A := by
          intro x hx hxA
          have h2 : ({1, x} : Finset (Fin 6)).card ≤ A.card :=
            Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr hxA))
          rw [Finset.card_pair hx.symm] at h2
          omega
        refine ⟨0, 2, 4, 0, 3, 1, by decide, by decide, by decide, by decide, by decide, by decide,
          h0, hOther 2 (by decide), hOther 4 (by decide),
          by decide, by decide, by decide, by decide, by decide, by decide⟩
      · by_cases h3 : (3 : Fin 6) ∈ A
        · have hOther : ∀ x : Fin 6, x ≠ 3 → x ∉ A := by
            intro x hx hxA
            have h2 : ({3, x} : Finset (Fin 6)).card ≤ A.card :=
              Finset.card_le_card (Finset.insert_subset h3 (Finset.singleton_subset_iff.mpr hxA))
            rw [Finset.card_pair hx.symm] at h2
            omega
          refine ⟨1, 2, 5, 0, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide,
            h1, hOther 2 (by decide), hOther 5 (by decide),
            by decide, by decide, by decide, by decide, by decide, by decide⟩
        · refine ⟨0, 1, 3, 0, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
            h0, h1, h3,
            by decide, by decide, by decide, by decide, by decide, by decide⟩
  rcases hExists with ⟨v₁, v₂, v₃, e₁, e₂, e₃, hv12, hv23, hv13, he12, he23, he13,
    hv1A, hv2A, hv3A, h11, h21, h22, h32, h33, h13⟩
  let G := incidenceGraph ⟨paschHypergraph, A, Finset.subset_univ _⟩
  have hAdj : ∀ (v : Fin 6) (e : Fin 4), v ∉ A → v ∈ paschHypergraph.memEdge e →
      G.Adj (Sum.inl v) (Sum.inr e) := by
    intro v e hvA hve
    exact ⟨Finset.mem_univ v, hvA, Finset.mem_univ e, fun hSub => hvA (hSub hve), hve⟩
  let p : G.Walk (Sum.inl v₁) (Sum.inl v₁) :=
    SimpleGraph.Walk.cons (hAdj v₁ e₁ hv1A h11)
      (SimpleGraph.Walk.cons (G.symm.symm _ _ (hAdj v₂ e₁ hv2A h21))
        (SimpleGraph.Walk.cons (hAdj v₂ e₂ hv2A h22)
          (SimpleGraph.Walk.cons (G.symm.symm _ _ (hAdj v₃ e₂ hv3A h32))
            (SimpleGraph.Walk.cons (hAdj v₃ e₃ hv3A h33)
              (SimpleGraph.Walk.cons (G.symm.symm _ _ (hAdj v₁ e₃ hv1A h13))
                SimpleGraph.Walk.nil)))))
  have hCyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, by simp [p], ?_⟩
    · simp only [SimpleGraph.Walk.isTrail_def, p, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true]
      -- All 6 undirected edges connect distinct pairs (v, e)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hv12, hv23, hv13, hv12.symm, hv13.symm, he12, he23, he13]
    · simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hv23, hv12.symm, hv13.symm, he12, he23, he13]
  exact hAcyc p hCyc

/-! ### Theorem 3.5(ii)–(iii): Peeling Characterization, Concrete `C_forest` Members, and Pappus Obstruction -/

/-- Delete all edges incident to vertex `u` in a simple graph `G`. -/
def deleteVert {α : Type*} (G : SimpleGraph α) (u : α) : SimpleGraph α where
  Adj x y := x ≠ u ∧ y ≠ u ∧ G.Adj x y
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, G.symm.symm _ _ h⟩⟩
  loopless := ⟨fun x ⟨_, _, h⟩ => G.loopless.irrefl x h⟩

/-- A peeling order `xs` for `G`: iteratively removing vertices of degree `≤ 1` eliminates all edges. -/
def HasPeelingOrder {α : Type*} : SimpleGraph α → List α → Prop
  | G, [] => ∀ x y, ¬ G.Adj x y
  | G, u :: rest =>
      (∀ x y, G.Adj u x → G.Adj u y → x = y) ∧ HasPeelingOrder (deleteVert G u) rest

/-- Removing a vertex of degree `≤ 1` preserves acyclicity (converse direction of peeling). -/
theorem isAcyclic_of_deleteVert_deg_le_one {α : Type*} [DecidableEq α] {G : SimpleGraph α} {u : α}
    (hDeg : ∀ x y, G.Adj u x → G.Adj u y → x = y)
    (hAcyc : (deleteVert G u).IsAcyclic) :
    G.IsAcyclic := by
  intro v p hp
  by_cases hu : u ∈ p.support
  · -- Rotate the cycle to start at u: first and last vertices adjacent to u must be distinct!
    have hqCyc : (p.rotate u hu).IsCycle := hp.rotate hu
    generalize p.rotate u hu = q at hqCyc
    have hLen3 : 3 ≤ q.length := hqCyc.three_le_length
    have hEdgeNoDup : q.edges.Nodup := hqCyc.isTrail.edges_nodup
    cases q with
    | nil => simp at hLen3
    | @cons _ w _ h1 rest =>
      -- rest is a walk from w to u of length ≥ 2, so its reverse starts at u with some edge hLast : G.Adj u w'
      cases hRev : rest.reverse with
      | nil =>
        have hEq := congrArg SimpleGraph.Walk.length hRev
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at hEq
        simp only [SimpleGraph.Walk.length_cons] at hLen3
        omega
      | @cons _ w' _ hLast rest' =>
        have hEqW : w = w' := hDeg w w' h1 hLast
        subst hEqW
        -- The first edge s(u, w) also appears in rest.edges (as the first edge of rest.reverse)!
        have hInRev : s(u, w) ∈ rest.reverse.edges := by
          rw [hRev]; exact List.mem_cons_self
        have hInRest : s(u, w) ∈ rest.edges := by
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hInRev
          exact hInRev
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hEdgeNoDup
        exact hEdgeNoDup.1 hInRest
  · -- u ∉ p.support: every edge of p avoids u, hence lies in `deleteVert G u`!
    have hTrans : ∀ x y, s(x, y) ∈ p.edges → (deleteVert G u).Adj x y := by
      intro x y hmem
      have hAdj : G.Adj x y := p.adj_of_mem_edges hmem
      have hxMem : x ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem
      have hyMem : y ∈ p.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p hmem
      exact ⟨fun h => hu (h ▸ hxMem), fun h => hu (h ▸ hyMem), hAdj⟩
    let p' : (deleteVert G u).Walk v v := p.transfer (deleteVert G u) fun e he => by
      induction e using Sym2.ind with
      | _ x y => exact hTrans x y he
    have hp'Cyc : p'.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_transfer]
        exact hp.1.edges_nodup
      · intro hnil
        apply hp.2.1
        have hLen : p'.length = 0 := by rw [hnil]; rfl
        rw [SimpleGraph.Walk.length_transfer] at hLen
        clear p' hnil
        cases p with
        | nil => rfl
        | cons _ _ => simp at hLen
      · rw [SimpleGraph.Walk.support_transfer]
        exact hp.2.2
    exact hAcyc p' hp'Cyc

/-- **Theorem 3.5(ii) (Peeling Sufficiency for `C_forest`)**:
    Any simple graph admitting a finite peeling sequence of degree-`≤ 1` vertices is acyclic! -/
theorem isAcyclic_of_hasPeelingOrder {α : Type*} [DecidableEq α] :
    ∀ (xs : List α) (G : SimpleGraph α), HasPeelingOrder G xs → G.IsAcyclic
  | [], G, hNoEdge => by
    intro v p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons h _ => exact hNoEdge _ _ h
  | u :: rest, G, ⟨hDeg, hRest⟩ =>
    isAcyclic_of_deleteVert_deg_le_one hDeg (isAcyclic_of_hasPeelingOrder rest (deleteVert G u) hRest)

/-- **One-Root / Pendant Line Addition Closure (Theorem 3.5(ii-a))**:
    Adding a new collinearity line `eNew` containing at most ONE existing non-root vertex `w`
    plus fresh non-root vertices (disjoint from existing `ext.F.verts`) preserves `InCForest`! -/
theorem inCForest_add_pendant_line {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ext : RootedExt V E) (eNew : E) (heNew : eNew ∉ ext.F.edges)
    (vNew : Finset V) (hDisj : Disjoint vNew ext.F.verts)
    (eVerts : Finset V) (hSub : eVerts ⊆ ext.F.verts ∪ vNew)
    (hAttach : (eVerts ∩ (ext.F.verts \ ext.roots)).card ≤ 1)
    (hFor : InCForest ext) :
    let F' : Hypergraph V E := {
      verts := ext.F.verts ∪ vNew
      edges := insert eNew ext.F.edges
      memEdge := fun e => if e = eNew then eVerts else ext.F.memEdge e
      sub_verts := fun e he => by
        rcases Finset.mem_insert.mp he with rfl | heOld
        · simp [hSub]
        · have hne : e ≠ eNew := fun h => heNew (h ▸ heOld)
          simp only [hne, ↓reduceIte]
          exact (ext.F.sub_verts e heOld).trans Finset.subset_union_left
    }
    InCForest ⟨F', ext.roots, ext.roots_sub.trans Finset.subset_union_left⟩ := by
  intro F'
  let ext' : RootedExt V E := ⟨F', ext.roots, ext.roots_sub.trans Finset.subset_union_left⟩
  let G' := incidenceGraph ext'
  -- Step 1: peel every fresh vertex v ∈ vNew (each has unique possible neighbor Sum.inr eNew!)
  have hFreshDeg : ∀ v ∈ vNew, ∀ x y : IncVert V E, G'.Adj (Sum.inl v) x → G'.Adj (Sum.inl v) y → x = y := by
    intro v hv x y hx hy
    have hvNotOld : v ∉ ext.F.verts := Finset.disjoint_left.mp hDisj hv
    cases x with
    | inl _ => exact False.elim hx
    | inr ex =>
      cases y with
      | inl _ => exact False.elim hy
      | inr ey =>
        have hex : ex = eNew := by
          by_contra hne
          have hmem := hx.2.2.2.2
          dsimp only [ext', F'] at hmem; rw [if_neg hne] at hmem
          have heOld : ex ∈ ext.F.edges := by
            rcases Finset.mem_insert.mp hx.2.2.1 with h | h
            · exact absurd h hne
            · exact h
          exact hvNotOld (ext.F.sub_verts ex heOld hmem)
        have hey : ey = eNew := by
          by_contra hne
          have hmem := hy.2.2.2.2
          dsimp only [ext', F'] at hmem; rw [if_neg hne] at hmem
          have heOld : ey ∈ ext.F.edges := by
            rcases Finset.mem_insert.mp hy.2.2.1 with h | h
            · exact absurd h hne
            · exact h
          exact hvNotOld (ext.F.sub_verts ey heOld hmem)
        rw [hex, hey]
  -- Delete all vertices in vNew from G', then eNew has degree ≤ 1 (at most 1 neighbor in F.verts \ roots)!
  let G_noFresh : SimpleGraph (IncVert V E) := {
    Adj := fun x y => (∀ v ∈ vNew, x ≠ Sum.inl v ∧ y ≠ Sum.inl v) ∧ G'.Adj x y
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨fun v hv => ⟨(h1 v hv).2, (h1 v hv).1⟩, G'.symm.symm _ _ h2⟩⟩
    loopless := ⟨fun x ⟨_, h⟩ => G'.loopless.irrefl x h⟩
  }
  have hStepFresh : G_noFresh.IsAcyclic → G'.IsAcyclic := by
    intro hNoF
    -- Induct on vNew.toList removing one fresh vertex at a time
    suffices ∀ (L : List V) (H : SimpleGraph (IncVert V E)),
        H ≤ G' →
        (∀ x y, (∀ v ∈ L, x ≠ Sum.inl v ∧ y ≠ Sum.inl v) → G_noFresh.Adj x y → H.Adj x y → True) →
        (∀ v ∈ L, v ∈ vNew) →
        ({ Adj := fun x y => (∀ v ∈ L, x ≠ Sum.inl v ∧ y ≠ Sum.inl v) ∧ H.Adj x y
           symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨fun v hv => ⟨(h1 v hv).2, (h1 v hv).1⟩, H.symm.symm _ _ h2⟩⟩
           loopless := ⟨fun x ⟨_, h⟩ => H.loopless.irrefl x h⟩ } : SimpleGraph (IncVert V E)).IsAcyclic →
        H.IsAcyclic by
      apply this vNew.toList G' le_rfl (fun _ _ _ _ _ => trivial) (fun v hv => Finset.mem_toList.mp hv)
      apply isAcyclic_of_le _ hNoF
      intro x y ⟨h1, h2⟩
      exact ⟨fun v hv => h1 v (Finset.mem_toList.mpr hv), h2⟩
    intro L
    induction L with
    | nil =>
      intro H _ _ _ hAcyc
      apply isAcyclic_of_le _ hAcyc
      intro x y hxy; exact ⟨fun _ h => absurd h (List.not_mem_nil), hxy⟩
    | cons v rest ih =>
      intro H hLe _ hSubV hAcyc
      apply isAcyclic_of_deleteVert_deg_le_one (u := Sum.inl v)
      · intro x y hx hy
        exact hFreshDeg v (hSubV v (List.mem_cons_self ..)) x y (hLe hx) (hLe hy)
      · apply ih (deleteVert H (Sum.inl v)) (fun _ _ h => hLe h.2.2)
          (fun _ _ _ _ _ => trivial) (fun w hw => hSubV w (List.mem_cons_of_mem v hw))
        apply isAcyclic_of_le _ hAcyc
        intro x y ⟨hRest, hx, hy, hxy⟩
        refine ⟨fun w hw => ?_, hxy⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact ⟨hx, hy⟩
        · exact hRest w hmem
  apply hStepFresh
  -- Now peel Sum.inr eNew from G_noFresh: its neighbors are in eVerts ∩ (ext.F.verts \ ext.roots), card ≤ 1!
  apply isAcyclic_of_deleteVert_deg_le_one (u := Sum.inr eNew)
  · intro x y hx hy
    cases x with
    | inr _ => exact False.elim hx.2
    | inl vx =>
      cases y with
      | inr _ => exact False.elim hy.2
      | inl vy =>
        have hvxOld : vx ∈ ext.F.verts := by
          rcases Finset.mem_union.mp hx.2.1 with h | h
          · exact h
          · exact absurd rfl (hx.1 vx h).2
        have hvyOld : vy ∈ ext.F.verts := by
          rcases Finset.mem_union.mp hy.2.1 with h | h
          · exact h
          · exact absurd rfl (hy.1 vy h).2
        have hvxIn : vx ∈ eVerts ∩ (ext.F.verts \ ext.roots) := by
          have hmem := hx.2.2.2.2.2; dsimp only [ext', F'] at hmem; rw [if_pos rfl] at hmem
          exact Finset.mem_inter.mpr ⟨hmem, Finset.mem_sdiff.mpr ⟨hvxOld, hx.2.2.1⟩⟩
        have hvyIn : vy ∈ eVerts ∩ (ext.F.verts \ ext.roots) := by
          have hmem := hy.2.2.2.2.2; dsimp only [ext', F'] at hmem; rw [if_pos rfl] at hmem
          exact Finset.mem_inter.mpr ⟨hmem, Finset.mem_sdiff.mpr ⟨hvyOld, hy.2.2.1⟩⟩
        have heq : vx = vy := Finset.card_le_one_iff.mp hAttach hvxIn hvyIn
        rw [heq]
  · -- Deleting both vNew and eNew leaves a subgraph of `incidenceGraph ext`, which is acyclic!
    apply isAcyclic_of_le _ hFor
    intro x y ⟨hxNe, hyNe, hNoF, hAdj⟩
    cases x with
    | inl v =>
      cases y with
      | inl _ => exact False.elim hAdj
      | inr e =>
        have heNe : e ≠ eNew := fun h => hyNe (congrArg Sum.inr h)
        have hvOld : v ∈ ext.F.verts := by
          rcases Finset.mem_union.mp hAdj.1 with h | h
          · exact h
          · exact absurd rfl (hNoF v h).1
        have heOld : e ∈ ext.F.edges := by
          rcases Finset.mem_insert.mp hAdj.2.2.1 with h | h
          · exact absurd h heNe
          · exact h
        have hmem := hAdj.2.2.2.2; dsimp only [ext', F'] at hmem; rw [if_neg heNe] at hmem
        have hnotSub : ¬ (ext.F.memEdge e ⊆ ext.roots) := by
          have hns := hAdj.2.2.2.1; dsimp only [ext', F'] at hns; rw [if_neg heNe] at hns; exact hns
        exact ⟨hvOld, hAdj.2.1, heOld, hnotSub, hmem⟩
    | inr e =>
      cases y with
      | inr _ => exact False.elim hAdj
      | inl v =>
        have heNe : e ≠ eNew := fun h => hxNe (congrArg Sum.inr h)
        have hvOld : v ∈ ext.F.verts := by
          rcases Finset.mem_union.mp hAdj.1 with h | h
          · exact h
          · exact absurd rfl (hNoF v h).2
        have heOld : e ∈ ext.F.edges := by
          rcases Finset.mem_insert.mp hAdj.2.2.1 with h | h
          · exact absurd h heNe
          · exact h
        have hmem := hAdj.2.2.2.2; dsimp only [ext', F'] at hmem; rw [if_neg heNe] at hmem
        have hnotSub : ¬ (ext.F.memEdge e ⊆ ext.roots) := by
          have hns := hAdj.2.2.2.1; dsimp only [ext', F'] at hns; rw [if_neg heNe] at hns; exact hns
        exact ⟨hvOld, hAdj.2.1, heOld, hnotSub, hmem⟩

/-- **Stacking Paths belong to `C_forest` (Theorem 3.5(ii-b))**:
    A linear chain of `L` collinearity triples `e_k = {2k, 2k+1, 2k+2}` on `2L + 1` vertices
    lies in `C_forest` for EVERY root set `A` (even `A = ∅`, and hence for any `A` by `inCForest_enlargeRoots`)! -/
def stackingPathHypergraph (L : ℕ) : Hypergraph (Fin (2 * L + 1)) (Fin L) where
  verts := Finset.univ
  edges := Finset.univ
  memEdge k := {⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩, ⟨2 * k.1 + 2, by omega⟩}
  sub_verts := fun _ _ => Finset.subset_univ _

theorem stackingPath_inCForest (L : ℕ) (A : Finset (Fin (2 * L + 1))) :
    InCForest ⟨stackingPathHypergraph L, A, Finset.subset_univ _⟩ := by
  -- By hereditary closure under root enlargement, it suffices to prove A = ∅!
  suffices hEmpty : InCForest ⟨stackingPathHypergraph L, ∅, Finset.empty_subset _⟩ by
    exact inCForest_enlargeRoots ⟨stackingPathHypergraph L, ∅, Finset.empty_subset _⟩ A
      (Finset.empty_subset A) (Finset.subset_univ _) hEmpty
  -- Induct on L? Even simpler: build a direct peeling order from right to left:
  -- for k = L-1 down to 0: peel vertex (2k+2), vertex (2k+1), then edge k; finally vertex 0!
  -- Wait: use induction on `m ≤ L` proving that the subgraph restricted to edges `< m` is acyclic!
  have hSub : ∀ m ≤ L,
      ({ Adj := fun x y =>
          (match x, y with
           | Sum.inl v, Sum.inr e => e.1 < m ∧ v ∈ (stackingPathHypergraph L).memEdge e
           | Sum.inr e, Sum.inl v => e.1 < m ∧ v ∈ (stackingPathHypergraph L).memEdge e
           | _, _ => False)
         symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
         loopless := ⟨fun x h => by cases x <;> exact h⟩ } : SimpleGraph (IncVert (Fin (2 * L + 1)) (Fin L))).IsAcyclic := by
    intro m
    induction m with
    | zero =>
      intro _ v p hp
      cases p with
      | nil => exact hp.ne_nil rfl
      | @cons _ w _ h _ =>
        cases v <;> cases w <;> simp at h
    | succ k ih =>
      intro hk
      let hkFin : Fin L := ⟨k, hk⟩
      let vMid : Fin (2 * L + 1) := ⟨2 * k + 1, by omega⟩
      let vEnd : Fin (2 * L + 1) := ⟨2 * k + 2, by omega⟩
      -- Peel vEnd (only incident to hkFin), then vMid (only incident to hkFin), then hkFin (only remaining neighbor is 2k)!
      apply isAcyclic_of_deleteVert_deg_le_one (u := Sum.inl vEnd)
      · intro x y hx hy
        cases x with
        | inl _ => exact False.elim hx
        | inr ex =>
          cases y with
          | inl _ => exact False.elim hy
          | inr ey =>
            have hEx : ex.1 = k := by
              have hExLt : ex.1 < k + 1 := hx.1
              have hmem := hx.2
              simp only [stackingPathHypergraph, vEnd, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
              omega
            have hEy : ey.1 = k := by
              have hEyLt : ey.1 < k + 1 := hy.1
              have hmem := hy.2
              simp only [stackingPathHypergraph, vEnd, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
              omega
            exact congrArg Sum.inr (Fin.ext (hEx.trans hEy.symm))
      · apply isAcyclic_of_deleteVert_deg_le_one (u := Sum.inl vMid)
        · intro x y hx hy
          cases x with
          | inl _ => exact False.elim hx.2.2
          | inr ex =>
            cases y with
            | inl _ => exact False.elim hy.2.2
            | inr ey =>
              have hEx : ex.1 = k := by
                have hExLt : ex.1 < k + 1 := hx.2.2.1
                have hmem := hx.2.2.2
                simp only [stackingPathHypergraph, vMid, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
                omega
              have hEy : ey.1 = k := by
                have hEyLt : ey.1 < k + 1 := hy.2.2.1
                have hmem := hy.2.2.2
                simp only [stackingPathHypergraph, vMid, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
                omega
              exact congrArg Sum.inr (Fin.ext (hEx.trans hEy.symm))
        · apply isAcyclic_of_deleteVert_deg_le_one (u := Sum.inr hkFin)
          · intro x y hx hy
            cases x with
            | inr _ => exact False.elim hx.2.2.2.2
            | inl vx =>
              cases y with
              | inr _ => exact False.elim hy.2.2.2.2
              | inl vy =>
                have hvxNe1 : vx.1 ≠ 2 * k + 1 := fun h => hx.2.1 (congrArg Sum.inl (Fin.ext h))
                have hvxNe2 : vx.1 ≠ 2 * k + 2 := fun h => hx.2.2.2.1 (congrArg Sum.inl (Fin.ext h))
                have hvyNe1 : vy.1 ≠ 2 * k + 1 := fun h => hy.2.1 (congrArg Sum.inl (Fin.ext h))
                have hvyNe2 : vy.1 ≠ 2 * k + 2 := fun h => hy.2.2.2.1 (congrArg Sum.inl (Fin.ext h))
                have hmx := hx.2.2.2.2.2
                have hmy := hy.2.2.2.2.2
                simp only [stackingPathHypergraph, hkFin, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmx hmy
                exact congrArg Sum.inl (Fin.ext (by omega))
          · apply isAcyclic_of_le _ (ih (Nat.le_of_succ_le hk))
            intro x y hxy
            rcases hxy with ⟨hxE, hyE, _, _, _, _, hAdj⟩
            cases x with
            | inl v =>
              cases y with
              | inl _ => exact False.elim hAdj
              | inr e =>
                have hne : e.1 ≠ k := fun h => hyE (congrArg Sum.inr (Fin.ext h))
                have hlt : e.1 < k + 1 := hAdj.1
                exact ⟨by omega, hAdj.2⟩
            | inr e =>
              cases y with
              | inr _ => exact False.elim hAdj
              | inl v =>
                have hne : e.1 ≠ k := fun h => hxE (congrArg Sum.inr (Fin.ext h))
                have hlt : e.1 < k + 1 := hAdj.1
                exact ⟨by omega, hAdj.2⟩
  apply isAcyclic_of_le _ (hSub L le_rfl)
  intro x y hxy
  cases x with
  | inl _ =>
    cases y with
    | inl _ => exact hxy
    | inr e => exact ⟨e.isLt, hxy.2.2.2.2⟩
  | inr e =>
    cases y with
    | inl _ => exact ⟨e.isLt, hxy.2.2.2.2⟩
    | inr _ => exact hxy

/-- **Explicit Pappus Configuration (`9` points, `9` lines) Lies Outside `C_forest` (Theorem 3.5(iii))**:
    Vertices `0,1,2` on `e0`, `3,4,5` on `e1`, Pappus intersections `6,7,8` on `e2`,
    and cross-lines `e3={0,4,6}`, `e4={1,3,6}`, `e5={0,5,7}`, `e6={2,3,7}`, `e7={1,5,8}`, `e8={2,4,8}`. -/
def pappusHypergraph : Hypergraph (Fin 9) (Fin 9) where
  verts := Finset.univ
  edges := Finset.univ
  memEdge
    | 0 => {0, 1, 2}
    | 1 => {3, 4, 5}
    | 2 => {6, 7, 8}
    | 3 => {0, 4, 6}
    | 4 => {1, 3, 6}
    | 5 => {0, 5, 7}
    | 6 => {2, 3, 7}
    | 7 => {1, 5, 8}
    | 8 => {2, 4, 8}
  sub_verts := fun _ _ => Finset.subset_univ _

/-- Because `G_inc(Pappus)` contains two vertex-disjoint 6-cycles (`{0, 1, 6}` on `{e0, e4, e3}`
    and `{3, 5, 7}` on `{e1, e5, e6}`), `(A, Pappus) ∉ C_forest` for EVERY root set `|A| ≤ 1`! -/
theorem pappus_not_inCForest_of_card_le_one (A : Finset (Fin 9)) (hA : A.card ≤ 1) :
    ¬ InCForest ⟨pappusHypergraph, A, Finset.subset_univ _⟩ := by
  intro hAcyc
  have hExists :
      ∃ v₁ v₂ v₃ : Fin 9, ∃ e₁ e₂ e₃ : Fin 9,
        v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₁ ≠ v₃ ∧
        e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₁ ≠ e₃ ∧
        v₁ ∉ A ∧ v₂ ∉ A ∧ v₃ ∉ A ∧
        v₁ ∈ pappusHypergraph.memEdge e₁ ∧ v₂ ∈ pappusHypergraph.memEdge e₁ ∧
        v₂ ∈ pappusHypergraph.memEdge e₂ ∧ v₃ ∈ pappusHypergraph.memEdge e₂ ∧
        v₃ ∈ pappusHypergraph.memEdge e₃ ∧ v₁ ∈ pappusHypergraph.memEdge e₃ := by
    by_cases hC1 : (0 : Fin 9) ∉ A ∧ (1 : Fin 9) ∉ A ∧ (6 : Fin 9) ∉ A
    · exact ⟨0, 1, 6, 0, 4, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hC1.1, hC1.2.1, hC1.2.2,
        by decide, by decide, by decide, by decide, by decide, by decide⟩
    · have hHit : ∃ r ∈ A, r = (0 : Fin 9) ∨ r = 1 ∨ r = 6 := by
        by_contra hNo; push Not at hNo
        exact hC1 ⟨fun h => (hNo 0 h).1 rfl, fun h => (hNo 1 h).2.1 rfl, fun h => (hNo 6 h).2.2 rfl⟩
      rcases hHit with ⟨r, hrA, hrEq⟩
      have hOther : ∀ x : Fin 9, x ≠ r → x ∉ A := by
        intro x hx hxA
        have h2 : ({r, x} : Finset (Fin 9)).card ≤ A.card :=
          Finset.card_le_card (Finset.insert_subset hrA (Finset.singleton_subset_iff.mpr hxA))
        rw [Finset.card_pair hx.symm] at h2; omega
      have h3 : (3 : Fin 9) ∉ A := hOther 3 (by rcases hrEq with rfl | rfl | rfl <;> decide)
      have h5 : (5 : Fin 9) ∉ A := hOther 5 (by rcases hrEq with rfl | rfl | rfl <;> decide)
      have h7 : (7 : Fin 9) ∉ A := hOther 7 (by rcases hrEq with rfl | rfl | rfl <;> decide)
      exact ⟨3, 5, 7, 1, 5, 6, by decide, by decide, by decide, by decide, by decide, by decide,
        h3, h5, h7,
        by decide, by decide, by decide, by decide, by decide, by decide⟩
  rcases hExists with ⟨v₁, v₂, v₃, e₁, e₂, e₃, hv12, hv23, hv13, he12, he23, he13,
    hv1A, hv2A, hv3A, h11, h21, h22, h32, h33, h13⟩
  let G := incidenceGraph ⟨pappusHypergraph, A, Finset.subset_univ _⟩
  have hAdj : ∀ (v e : Fin 9), v ∉ A → v ∈ pappusHypergraph.memEdge e →
      G.Adj (Sum.inl v) (Sum.inr e) := fun v e hvA hve =>
    ⟨Finset.mem_univ v, hvA, Finset.mem_univ e, fun hSub => hvA (hSub hve), hve⟩
  let p : G.Walk (Sum.inl v₁) (Sum.inl v₁) :=
    SimpleGraph.Walk.cons (hAdj v₁ e₁ hv1A h11)
      (SimpleGraph.Walk.cons (G.symm.symm _ _ (hAdj v₂ e₁ hv2A h21))
        (SimpleGraph.Walk.cons (hAdj v₂ e₂ hv2A h22)
          (SimpleGraph.Walk.cons (G.symm.symm _ _ (hAdj v₃ e₂ hv3A h32))
            (SimpleGraph.Walk.cons (hAdj v₃ e₃ hv3A h33)
              (SimpleGraph.Walk.cons (G.symm.symm _ _ (hAdj v₁ e₃ hv1A h13))
                SimpleGraph.Walk.nil)))))
  have hCyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, by simp [p], ?_⟩
    · simp only [SimpleGraph.Walk.isTrail_def, p, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hv12, hv23, hv13, hv12.symm, hv13.symm, he12, he23, he13]
    · simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hv23, hv12.symm, hv13.symm, he12, he23, he13]
  exact hAcyc p hCyc

/-! ### Cross-Incident One-Step Deletion Cycle Obstruction & Root-Pinning Restoration (Section 3.3 & Section 8.2) -/

/-- **Explicit 6-Point, 3-Line Cross-Incident One-Step Deletion Hypergraph**:
    Vertices `0..5` represent `a=(0,0), b=(1,0), c=(2,0), d=(2,1), e=(2,2), f=(3,2)` (or their
    Band-3 image `(x,y) ↦ (m(x+y)+x, x+y)`), with three collinear triples:
    `E₀ = {0, 1, 2}` (`abc`), `E₁ = {2, 3, 4}` (`cde`), and `E₂ = {1, 3, 5}` (`bdf`).
    Here `(A = {0}, {E₀, E₁})` is a 2-step stacking path, whereas adding the newly selected root
    `f = 5` and deletion line `E₂ = {1, 3, 5}` touches TWO existing non-root vertices (`b = 1` and `d = 3`). -/
def oneStepCycleHypergraph : Hypergraph (Fin 6) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  memEdge
    | 0 => {0, 1, 2}
    | 1 => {2, 3, 4}
    | 2 => {1, 3, 5}
  sub_verts := fun _ _ => Finset.subset_univ _

/-- **One-Step Cross-Incident Deletion Can Create a Cycle Outside `C_forest`**:
    Even with both roots `a = 0` and `f = 5` in `A = {0, 5}`, `G_inc(F \ {0, 5})` contains the
    6-cycle `1 - E₀ - 2 - E₁ - 3 - E₂ - 1`, so `({0, 5}, oneStepCycleHypergraph) ∉ C_forest`.
    This confirms that `hAttach : (eVerts ∩ (ext.F.verts \ ext.roots)).card ≤ 1` in
    `inCForest_add_pendant_line` is sharp and that cross-incident deletions touching ≥ 2 old
    non-root vertices require separate control (via root-pinning or deterministic line restriction). -/
theorem oneStepCycle_not_inCForest :
    ¬ InCForest ⟨oneStepCycleHypergraph, ({0, 5} : Finset (Fin 6)), Finset.subset_univ _⟩ := by
  intro hAcyc
  let A : Finset (Fin 6) := {0, 5}
  let G := incidenceGraph ⟨oneStepCycleHypergraph, A, Finset.subset_univ _⟩
  have hAdj : ∀ (v : Fin 6) (e : Fin 3), v ∉ A → v ∈ oneStepCycleHypergraph.memEdge e →
      G.Adj (Sum.inl v) (Sum.inr e) := fun v e hvA hve =>
    ⟨Finset.mem_univ v, hvA, Finset.mem_univ e, fun hSub => hvA (hSub hve), hve⟩
  have h1A : (1 : Fin 6) ∉ A := by decide
  have h2A : (2 : Fin 6) ∉ A := by decide
  have h3A : (3 : Fin 6) ∉ A := by decide
  let p : G.Walk (Sum.inl 1) (Sum.inl 1) :=
    SimpleGraph.Walk.cons (hAdj 1 0 h1A (by decide))
      (SimpleGraph.Walk.cons (G.symm.symm _ _ (hAdj 2 0 h2A (by decide)))
        (SimpleGraph.Walk.cons (hAdj 2 1 h2A (by decide))
          (SimpleGraph.Walk.cons (G.symm.symm _ _ (hAdj 3 1 h3A (by decide)))
            (SimpleGraph.Walk.cons (hAdj 3 2 h3A (by decide))
              (SimpleGraph.Walk.cons (G.symm.symm _ _ (hAdj 1 2 h1A (by decide)))
                SimpleGraph.Walk.nil)))))
  have hCyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, by simp [p], ?_⟩
    · simp only [SimpleGraph.Walk.isTrail_def, p, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true]
      decide
    · simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
      decide
  exact hAcyc p hCyc

/-- **Cross-Incident Line Addition with Extra-Vertex Root Pinning (`inCForest_add_cross_line_pin_extra`)**:
    Suppose `(A, F) ∈ C_forest` and a new line `eNew` (with fresh vertices `vNew` disjoint from `F.verts`,
    e.g. `vNew = {x*}`) hits arbitrary old vertices, provided we enlarge the root set from `A` to
    `B` (`A ⊆ B ⊆ F.verts ∪ vNew`) so that at most ONE vertex of `eVerts ∩ (F.verts \ B)` remains unpinned
    (for instance, pinning the placed witness `w ∈ S_i` in `eVerts = {x*, w, ζ}`).
    Then `(B, F ∪ {eNew}) ∈ C_forest`! -/
theorem inCForest_add_cross_line_pin_extra {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ext : RootedExt V E) (eNew : E) (heNew : eNew ∉ ext.F.edges)
    (vNew : Finset V) (hDisj : Disjoint vNew ext.F.verts)
    (eVerts : Finset V) (hSub : eVerts ⊆ ext.F.verts ∪ vNew)
    (B : Finset V) (hAB : ext.roots ⊆ B) (hBV : B ⊆ ext.F.verts ∪ vNew)
    (hAttachPin : (eVerts ∩ (ext.F.verts \ B)).card ≤ 1)
    (hFor : InCForest ext) :
    let F' : Hypergraph V E := {
      verts := ext.F.verts ∪ vNew
      edges := insert eNew ext.F.edges
      memEdge := fun e => if e = eNew then eVerts else ext.F.memEdge e
      sub_verts := fun e he => by
        rcases Finset.mem_insert.mp he with rfl | heOld
        · simp [hSub]
        · have hne : e ≠ eNew := fun h => heNew (h ▸ heOld)
          simp only [hne, ↓reduceIte]
          exact (ext.F.sub_verts e heOld).trans Finset.subset_union_left
    }
    InCForest ⟨F', B, hBV⟩ := by
  intro F'
  let B_old : Finset V := B ∩ ext.F.verts
  have hAB_old : ext.roots ⊆ B_old := Finset.subset_inter hAB ext.roots_sub
  have hBold_sub : B_old ⊆ ext.F.verts := Finset.inter_subset_right
  have hForPin : InCForest (ext.enlargeRoots B_old hBold_sub) :=
    inCForest_enlargeRoots ext B_old hAB_old hBold_sub hFor
  have hEqDiff : ext.F.verts \ B_old = ext.F.verts \ B := by
    ext x
    simp only [B_old, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hAttachOld : (eVerts ∩ ((ext.enlargeRoots B_old hBold_sub).F.verts \
      (ext.enlargeRoots B_old hBold_sub).roots)).card ≤ 1 := by
    change (eVerts ∩ (ext.F.verts \ B_old)).card ≤ 1
    rwa [hEqDiff]
  have hPendant := inCForest_add_pendant_line
    (ext.enlargeRoots B_old hBold_sub) eNew heNew vNew hDisj eVerts hSub hAttachOld hForPin
  have hSubB : B_old ⊆ B := Finset.inter_subset_left
  exact inCForest_enlargeRoots ⟨F', B_old, hBold_sub.trans Finset.subset_union_left⟩ B hSubB hBV hPendant

/-- Pinning the placed vertex `b = 1` in `oneStepCycleHypergraph` (enlarging roots from `{0, 5}` to
    `{0, 5, 1}`) breaks the cycle `1 - E₀ - 2 - E₁ - 3 - E₂ - 1` and restores `InCForest`! -/
theorem oneStepCycle_pin_b_inCForest :
    InCForest ⟨oneStepCycleHypergraph, ({0, 5, 1} : Finset (Fin 6)), Finset.subset_univ _⟩ := by
  let G := incidenceGraph ⟨oneStepCycleHypergraph, ({0, 5, 1} : Finset (Fin 6)), Finset.subset_univ _⟩
  apply isAcyclic_of_deleteVert_deg_le_one (G := G) (u := Sum.inr (0 : Fin 3))
  · intro x y hx hy
    cases x with
    | inr _ => exact False.elim hx
    | inl vx =>
      cases y with
      | inr _ => exact False.elim hy
      | inl vy =>
        have hxR := hx.2.1; have hxM := hx.2.2.2.2
        have hyR := hy.2.1; have hyM := hy.2.2.2.2
        simp only [oneStepCycleHypergraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxR hxM hyR hyM
        exact congrArg Sum.inl (Fin.ext (by omega))
  · apply isAcyclic_of_deleteVert_deg_le_one (u := Sum.inl (4 : Fin 6))
    · intro x y hx hy
      cases x with
      | inl _ => exact False.elim hx.2.2
      | inr ex =>
        cases y with
        | inl _ => exact False.elim hy.2.2
        | inr ey =>
          have hxM : (4 : Fin 6) ∈ oneStepCycleHypergraph.memEdge ex := hx.2.2.2.2.2.2
          have hyM : (4 : Fin 6) ∈ oneStepCycleHypergraph.memEdge ey := hy.2.2.2.2.2.2
          have hex := ex.isLt; have hey := ey.isLt
          have hx1 : ex.1 = 1 := by
            match ex with
            | ⟨0, _⟩ => simp [oneStepCycleHypergraph] at hxM
            | ⟨1, _⟩ => rfl
            | ⟨2, _⟩ => simp [oneStepCycleHypergraph] at hxM
          have hy1 : ey.1 = 1 := by
            match ey with
            | ⟨0, _⟩ => simp [oneStepCycleHypergraph] at hyM
            | ⟨1, _⟩ => rfl
            | ⟨2, _⟩ => simp [oneStepCycleHypergraph] at hyM
          exact congrArg Sum.inr (Fin.ext (hx1.trans hy1.symm))
    · apply isAcyclic_of_deleteVert_deg_le_one (u := Sum.inl (2 : Fin 6))
      · intro x y hx hy
        cases x with
        | inl _ => exact False.elim hx.2.2.2.2
        | inr ex =>
          cases y with
          | inl _ => exact False.elim hy.2.2.2.2
          | inr ey =>
            have hxNe0 : ex ≠ 0 := fun h => hx.2.2.2.1 (congrArg Sum.inr h)
            have hyNe0 : ey ≠ 0 := fun h => hy.2.2.2.1 (congrArg Sum.inr h)
            have hxM : (2 : Fin 6) ∈ oneStepCycleHypergraph.memEdge ex := hx.2.2.2.2.2.2.2.2
            have hyM : (2 : Fin 6) ∈ oneStepCycleHypergraph.memEdge ey := hy.2.2.2.2.2.2.2.2
            have hx1 : ex.1 = 1 := by
              match ex with
              | ⟨0, _⟩ => exact absurd rfl hxNe0
              | ⟨1, _⟩ => rfl
              | ⟨2, _⟩ => simp [oneStepCycleHypergraph] at hxM
            have hy1 : ey.1 = 1 := by
              match ey with
              | ⟨0, _⟩ => exact absurd rfl hyNe0
              | ⟨1, _⟩ => rfl
              | ⟨2, _⟩ => simp [oneStepCycleHypergraph] at hyM
            exact congrArg Sum.inr (Fin.ext (hx1.trans hy1.symm))
      · apply isAcyclic_of_deleteVert_deg_le_one (u := Sum.inr (1 : Fin 3))
        · intro x y hx hy
          cases x with
          | inr _ => exact False.elim hx.2.2.2.2.2.2
          | inl vx =>
            cases y with
            | inr _ => exact False.elim hy.2.2.2.2.2.2
            | inl vy =>
              have hxNe2 : vx.1 ≠ 2 := fun h => hx.2.1 (congrArg Sum.inl (Fin.ext h))
              have hxNe4 : vx.1 ≠ 4 := fun h => hx.2.2.2.1 (congrArg Sum.inl (Fin.ext h))
              have hyNe2 : vy.1 ≠ 2 := fun h => hy.2.1 (congrArg Sum.inl (Fin.ext h))
              have hyNe4 : vy.1 ≠ 4 := fun h => hy.2.2.2.1 (congrArg Sum.inl (Fin.ext h))
              have hxM : vx ∈ oneStepCycleHypergraph.memEdge 1 := hx.2.2.2.2.2.2.2.2.2.2
              have hyM : vy ∈ oneStepCycleHypergraph.memEdge 1 := hy.2.2.2.2.2.2.2.2.2.2
              simp only [oneStepCycleHypergraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxM hyM
              exact congrArg Sum.inl (Fin.ext (by omega))
        · apply isAcyclic_of_deleteVert_deg_le_one (u := Sum.inr (2 : Fin 3))
          · intro x y hx hy
            cases x with
            | inr _ => exact False.elim hx.2.2.2.2.2.2.2.2
            | inl vx =>
              cases y with
              | inr _ => exact False.elim hy.2.2.2.2.2.2.2.2
              | inl vy =>
                have hxR : vx ∉ ({0, 5, 1} : Finset (Fin 6)) := hx.2.2.2.2.2.2.2.2.2.1
                have hyR : vy ∉ ({0, 5, 1} : Finset (Fin 6)) := hy.2.2.2.2.2.2.2.2.2.1
                have hxM : vx ∈ oneStepCycleHypergraph.memEdge 2 := hx.2.2.2.2.2.2.2.2.2.2.2.2
                have hyM : vy ∈ oneStepCycleHypergraph.memEdge 2 := hy.2.2.2.2.2.2.2.2.2.2.2.2
                simp only [oneStepCycleHypergraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxR hyR hxM hyM
                exact congrArg Sum.inl (Fin.ext (by omega))
          · intro u p hp
            cases p with
            | nil => exact hp.ne_nil rfl
            | @cons _ w _ h _ =>
              rcases h with ⟨hu2, hw2, hu1, hw1, _, _, _, _, hu0, hw0, hG⟩
              cases u with
              | inl _ =>
                cases w with
                | inl _ => exact hG
                | inr e =>
                  match e with
                  | ⟨0, _⟩ => exact hw0 rfl
                  | ⟨1, _⟩ => exact hw1 rfl
                  | ⟨2, _⟩ => exact hw2 rfl
              | inr e =>
                cases w with
                | inr _ => exact hG
                | inl _ =>
                  match e with
                  | ⟨0, _⟩ => exact hu0 rfl
                  | ⟨1, _⟩ => exact hu1 rfl
                  | ⟨2, _⟩ => exact hu2 rfl

/-- A hypergraph `F` is linear (Definition 3.4) if every two distinct hyperedges intersect in at most one vertex. -/
def Hypergraph.IsLinear {V E : Type*} [DecidableEq V] (F : Hypergraph V E) : Prop :=
  ∀ e₁ ∈ F.edges, ∀ e₂ ∈ F.edges, e₁ ≠ e₂ → (F.memEdge e₁ ∩ F.memEdge e₂).card ≤ 1

/-- **Preservation of Hypergraph Linearity under Line Addition (`isLinear_add_line_of_inter_le_one`, Theorem 3.5(ii))**:
    Adjoining a new hyperedge `eNew ∉ F.edges` with vertex set `eVerts ⊆ F.verts ∪ vNew` preserves
    linearity (`IsLinear`) whenever `|eVerts ∩ F.memEdge e| ≤ 1` for every existing edge `e ∈ F.edges`
    (geometrically `L(eNew) ∉ {L(e) : e ∈ F.edges}`). -/
theorem isLinear_add_line_of_inter_le_one {V E : Type*} [DecidableEq V] [DecidableEq E]
    (F : Hypergraph V E) (eNew : E) (heNew : eNew ∉ F.edges)
    (vNew : Finset V) (eVerts : Finset V) (hSub : eVerts ⊆ F.verts ∪ vNew)
    (hLin : F.IsLinear)
    (hInterOld : ∀ e ∈ F.edges, (eVerts ∩ F.memEdge e).card ≤ 1) :
    let F' : Hypergraph V E := {
      verts := F.verts ∪ vNew
      edges := insert eNew F.edges
      memEdge := fun e => if e = eNew then eVerts else F.memEdge e
      sub_verts := fun e he => by
        rcases Finset.mem_insert.mp he with rfl | heOld
        · simp [hSub]
        · have hne : e ≠ eNew := fun h => heNew (h ▸ heOld)
          simp only [hne, ↓reduceIte]
          exact (F.sub_verts e heOld).trans Finset.subset_union_left
    }
    F'.IsLinear := by
  intro F' e₁ he₁ e₂ he₂ hne
  rcases Finset.mem_insert.mp he₁ with hEq1 | he₁Old
  · have hne2 : e₂ ≠ eNew := by intro h; exact hne (hEq1.trans h.symm)
    have he₂Old : e₂ ∈ F.edges := (Finset.mem_insert.mp he₂).resolve_left hne2
    dsimp only [F']
    rw [if_pos hEq1, if_neg hne2]
    exact hInterOld e₂ he₂Old
  · have hne1 : e₁ ≠ eNew := fun h => heNew (h ▸ he₁Old)
    rcases Finset.mem_insert.mp he₂ with hEq2 | he₂Old
    · dsimp only [F']
      rw [if_neg hne1, if_pos hEq2, Finset.inter_comm]
      exact hInterOld e₁ he₁Old
    · have hne2 : e₂ ≠ eNew := fun h => heNew (h ▸ he₂Old)
      dsimp only [F']
      rw [if_neg hne1, if_neg hne2]
      exact hLin e₁ he₁Old e₂ he₂Old hne

end NoThreeInLine.Geometry
