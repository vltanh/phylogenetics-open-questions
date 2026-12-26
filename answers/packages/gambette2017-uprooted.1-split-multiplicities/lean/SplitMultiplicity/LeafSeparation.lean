import SplitMultiplicity.CyclePort
import SplitMultiplicity.GraphInterface

/-!
# Leaf separation from literal graph degrees and sparsity

No injectivity of bridge split labels is assumed in this module. We derive it
from minimum degree three at every unlabelled vertex and the concrete hereditary
edge bound `2 * |E(U)| + 3 ≤ 3 * |U|` for every nonempty vertex set U.

The proof counts endpoint incidences. A nonempty label-free set would have at
least three incidences per vertex, so it cannot have only two boundary edges.
The symmetric difference of two distinct bridge shores has at most two boundary
edges; if the labelled shores agreed, that difference would be label-free.

Kernel-checked proof library; see docs/SCOPE.md for the formal boundaries.
-/

open scoped BigOperators

namespace SplitMultiplicity.BridgeCuts.EdgeGraph

universe u v w

variable {V : Type u} {E : Type v} {X : Type w}
variable [DecidableEq E] [Fintype V] [Fintype E]

/-- Literal degree, counting a loop twice. The sparsity hypothesis itself
excludes loops, but the incidence identity does not need that restriction. -/
noncomputable def degree (G : EdgeGraph V E) (x : V) : ℕ := by
  classical
  exact ∑ e : E, ((if G.left e = x then 1 else 0) +
    (if G.right e = x then 1 else 0))

noncomputable def internalEdges (G : EdgeGraph V E) (U : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => G.left e ∈ U ∧ G.right e ∈ U)

noncomputable def boundaryEdges (G : EdgeGraph V E) (U : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter (fun e =>
    (G.left e ∈ U ∧ G.right e ∉ U) ∨ (G.right e ∈ U ∧ G.left e ∉ U))

@[simp] theorem mem_boundaryEdges (G : EdgeGraph V E) (U : Finset V) (e : E) :
    e ∈ G.boundaryEdges U ↔
      (G.left e ∈ U ∧ G.right e ∉ U) ∨ (G.right e ∈ U ∧ G.left e ∉ U) := by
  classical
  simp [boundaryEdges]

/-- The hereditary edge-count condition, independent of labels and cuts. -/
def ThreeSparse (G : EdgeGraph V E) : Prop :=
  ∀ U : Finset V, U.Nonempty → 2 * (G.internalEdges U).card + 3 ≤ 3 * U.card

/-- The exact handshake identity for any vertex set and actual edge tokens. -/
theorem degree_sum_eq (G : EdgeGraph V E) (U : Finset V) :
    (∑ x ∈ U, G.degree x) =
      2 * (G.internalEdges U).card + (G.boundaryEdges U).card := by
  classical
  calc
    (∑ x ∈ U, G.degree x) =
        ∑ e : E, ((if G.left e ∈ U then 1 else 0) +
          (if G.right e ∈ U then 1 else 0)) := by
      unfold degree
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq]
    _ = ∑ e : E, (2 * (if G.left e ∈ U ∧ G.right e ∈ U then 1 else 0) +
        (if (G.left e ∈ U ∧ G.right e ∉ U) ∨
          (G.right e ∈ U ∧ G.left e ∉ U) then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hl : G.left e ∈ U <;> by_cases hr : G.right e ∈ U <;> simp [hl, hr]
    _ = 2 * (G.internalEdges U).card + (G.boundaryEdges U).card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_boole, internalEdges, boundaryEdges]
      norm_cast

/-- A small boundary cannot hide a nonempty set of unlabelled vertices. -/
theorem exists_label_of_boundary_le_two (G : EdgeGraph V E) (leaf : X → V)
    (hdegree : ∀ x, x ∉ Set.range leaf → 3 ≤ G.degree x)
    (hsparse : G.ThreeSparse) (U : Finset V) (hU : U.Nonempty)
    (hboundary : (G.boundaryEdges U).card ≤ 2) :
    ∃ x : X, leaf x ∈ U := by
  classical
  by_contra hnone
  have hmin : ∀ x ∈ U, 3 ≤ G.degree x := by
    intro x hx
    apply hdegree x
    rintro ⟨a, ha⟩
    apply hnone
    exact ⟨a, by simpa only [ha] using hx⟩
  have hsum : 3 * U.card ≤ ∑ x ∈ U, G.degree x := by
    calc
      3 * U.card = ∑ _x ∈ U, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ U, G.degree x := Finset.sum_le_sum hmin
  have hcount := G.degree_sum_eq U
  have hs := hsparse U hU
  omega

/-- The actual vertex component of an anchor after deleting F. -/
noncomputable def componentVertices (G : EdgeGraph V E) (F : Finset E)
    (anchor : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => G.ReachAfter F anchor x)

@[simp] theorem mem_componentVertices (G : EdgeGraph V E) (F : Finset E)
    (anchor x : V) : x ∈ G.componentVertices F anchor ↔ G.ReachAfter F anchor x := by
  classical
  simp [componentVertices]

private theorem reach_predicate_iff (G : EdgeGraph V E) (active : E → Prop)
    (P : V → Prop) (hedge : ∀ e, active e → (P (G.left e) ↔ P (G.right e)))
    {a b : V} (hab : G.Reach active a b) : P a ↔ P b := by
  induction hab with
  | rel a b h =>
      rcases h with ⟨e, he, rfl, rfl⟩
      exact hedge e he
  | refl a => exact Iff.rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h k ih ik => exact ih.trans ik

theorem component_edge_iff (G : EdgeGraph V E) (F : Finset E)
    (anchor : V) (e : E) (he : e ∉ F) :
    G.left e ∈ G.componentVertices F anchor ↔
      G.right e ∈ G.componentVertices F anchor := by
  classical
  rw [G.mem_componentVertices, G.mem_componentVertices]
  have hedge := G.reach_edge (fun f => f ∉ F) e he
  constructor
  · intro h
    exact Relation.EqvGen.trans _ _ _ h hedge
  · intro h
    exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hedge)

/-- No surviving edge crosses an actual connected component. -/
theorem boundary_component_subset (G : EdgeGraph V E) (F : Finset E)
    (anchor : V) : G.boundaryEdges (G.componentVertices F anchor) ⊆ F := by
  classical
  intro e he
  by_contra heF
  have hc := G.component_edge_iff F anchor e heF
  have hb := (G.mem_boundaryEdges _ e).mp he
  tauto

/-- A bridge crosses the actual anchor component of its own deletion. -/
theorem bridge_mem_boundary_component (G : EdgeGraph V E) (anchor : V) (e : E)
    (hconnected : G.ConnectedAfter ∅) (hbridge : G.IsCut {e}) :
    e ∈ G.boundaryEdges (G.componentVertices {e} anchor) := by
  classical
  by_contra hcross
  have heq : G.left e ∈ G.componentVertices {e} anchor ↔
      G.right e ∈ G.componentVertices {e} anchor := by
    have hnot := mt (G.mem_boundaryEdges _ e).mpr hcross
    tauto
  have hedge : ∀ f, f ∉ (∅ : Finset E) →
      (G.left f ∈ G.componentVertices {e} anchor ↔
        G.right f ∈ G.componentVertices {e} anchor) := by
    intro f hf
    by_cases hfe : f = e
    · simpa only [hfe] using heq
    · exact G.component_edge_iff {e} anchor f (by simpa using hfe)
  have hall : ∀ x, G.ReachAfter {e} anchor x := by
    intro x
    have hiff := G.reach_predicate_iff (fun f => f ∉ (∅ : Finset E))
      (fun y => y ∈ G.componentVertices {e} anchor) hedge (hconnected anchor x)
    apply (G.mem_componentVertices {e} anchor x).mp
    apply hiff.mp
    exact (G.mem_componentVertices {e} anchor anchor).mpr (Relation.EqvGen.refl _)
  apply hbridge
  intro x y
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hall x)) (hall y)

private noncomputable def vertexDifference (A B : Finset V) : Finset V := by
  classical
  exact (A \ B) ∪ (B \ A)

private theorem mem_vertexDifference (A B : Finset V) (x : V) :
    x ∈ vertexDifference A B ↔ ¬ (x ∈ A ↔ x ∈ B) := by
  classical
  simp only [vertexDifference, Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- Two actual bridge shores can differ only across their two deleted edges. -/
private theorem boundary_vertexDifference_subset (G : EdgeGraph V E)
    (anchor : V) (e f : E) :
    G.boundaryEdges (vertexDifference
      (G.componentVertices {e} anchor) (G.componentVertices {f} anchor)) ⊆ {e, f} := by
  classical
  intro g hg
  by_contra hgf
  have hge : g ≠ e := by intro h; exact hgf (by simp [h])
  have hgf' : g ≠ f := by intro h; exact hgf (by simp [h])
  have he := G.component_edge_iff {e} anchor g (by simpa using hge)
  have hf := G.component_edge_iff {f} anchor g (by simpa using hgf')
  have hb := (G.mem_boundaryEdges _ g).mp hg
  simp only [mem_vertexDifference] at hb
  tauto

/-- Distinct bridges have distinct labelled shores under explicit degree and
edge-count hypotheses. Injectivity is the conclusion, not an input. -/
theorem bridge_leafComponent_injective (G : EdgeGraph V E) (leaf : X → V)
    (anchor : X) (hconnected : G.ConnectedAfter ∅)
    (hdegree : ∀ x, x ∉ Set.range leaf → 3 ≤ G.degree x)
    (hsparse : G.ThreeSparse) {e f : E}
    (he : G.IsCut {e}) (hf : G.IsCut {f})
    (hshore : G.leafComponent {e} leaf anchor = G.leafComponent {f} leaf anchor) :
    e = f := by
  classical
  by_contra hne
  let A := G.componentVertices {e} (leaf anchor)
  let B := G.componentVertices {f} (leaf anchor)
  have hAB : A ≠ B := by
    intro hab
    have heA : e ∈ G.boundaryEdges A :=
      G.bridge_mem_boundary_component (leaf anchor) e hconnected he
    have heB : e ∈ G.boundaryEdges B := by
      rw [← hab]
      exact heA
    have hef : e ∈ ({f} : Finset E) := G.boundary_component_subset {f} (leaf anchor) heB
    exact hne (Finset.mem_singleton.mp hef)
  let U := vertexDifference A B
  have hU : U.Nonempty := by
    have hex : ∃ x, ¬ (x ∈ A ↔ x ∈ B) := by
      by_contra! h
      exact hAB (Finset.ext h)
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, (mem_vertexDifference A B x).mpr hx⟩
  have hbound : (G.boundaryEdges U).card ≤ 2 := by
    have hsub : G.boundaryEdges U ⊆ ({e, f} : Finset E) :=
      G.boundary_vertexDifference_subset (leaf anchor) e f
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  obtain ⟨x, hx⟩ := G.exists_label_of_boundary_le_two leaf hdegree hsparse U hU hbound
  have hlabel : leaf x ∈ A ↔ leaf x ∈ B := by
    have h := Set.ext_iff.mp hshore x
    simpa only [A, B, mem_componentVertices, leafComponent, Set.mem_setOf_eq] using h
  exact ((mem_vertexDifference A B (leaf x)).mp hx) hlabel

/-- The actual graph decoder now needs only explicit local degree and
hereditary edge-count hypotheses, rather than an assumed split injection. -/
theorem recover_contracted_edges_of_sparse [DecidableEq (Set X)]
    (G : EdgeGraph V E) (B C : Finset E)
    (hsub : C ⊆ B) (leaf : X → V) (anchor : X)
    (hconnected : G.ConnectedAfter ∅) (hbridges : ∀ e ∈ B, G.IsCut {e})
    (hdegree : ∀ x, x ∉ Set.range leaf → 3 ≤ G.degree x)
    (hsparse : G.ThreeSparse) :
    B.filter (fun e => G.leafComponent {e} leaf anchor ∉
      SplitMultiplicity.decode
        ((G.contract B).multiplicity (fun x => G.quotientMap B (leaf x)) anchor)
        (B.image (fun e => G.leafComponent {e} leaf anchor))
        ((G.contract C).multiplicity (fun x => G.quotientMap C (leaf x)) anchor)) = C := by
  classical
  exact G.recover_contracted_edges B C hsub leaf anchor hconnected hbridges
    (fun e he f hf hshore =>
      G.bridge_leafComponent_injective leaf anchor hconnected hdegree hsparse
        (hbridges e he) (hbridges f hf) hshore)

end SplitMultiplicity.BridgeCuts.EdgeGraph
