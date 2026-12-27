module

public import MinimalParents.Defs

@[expose] public noncomputable section

set_option autoImplicit false

namespace MinimalParents

open scoped Classical BigOperators

theorem privateCriterion {n s : ℕ} (a : Taxon n) (p : Inputs n s) (t : System n) :
    minimal a p t ↔ topology a t ∧ displays p t ∧ ∀ c ∈ t, ∃ j, sole p t c j := by
  sorry

theorem edgeBound {n s : ℕ} (a : Taxon n) (p : Inputs n s) (t : System n)
    (h : minimal a p t) : t.card ≤ s := by
  sorry

theorem oneSplit_minimal_iff {n : ℕ} (a : Taxon n) (A B : Side n) (t : System n)
    (ha : a ∈ A) (hdis : Disjoint A B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    minimal a (fun _ : Fin 1 => (A, B)) t ↔
      ∃ free : Side n, free ⊆ Finset.univ \ (A ∪ B) ∧ t = {B ∪ free} := by
  sorry

theorem oneSplit_count {n : ℕ} (a : Taxon n) (A B : Side n)
    (ha : a ∈ A) (hdis : Disjoint A B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    (Finset.univ.filter (fun t : System n => minimal a (fun _ : Fin 1 => (A, B)) t)).card =
      2 ^ (Finset.univ \ (A ∪ B)).card := by
  sorry

theorem acceptedLists_iff {n s : ℕ} (a : Taxon n) (p : Inputs n s) (g : Frame s)
    (taxa : List (Taxon n)) (h : HullState s) (choices : List (Vertex s)) :
    choices ∈ acceptedLists a p g taxa h ↔ acceptedTrace a p g taxa h choices := by
  sorry

theorem completions_card {n s : ℕ} (a : Taxon n) (p : Inputs n s) (g : Frame s)
    (taxa : List (Taxon n)) (h : HullState s) :
    completions a p g taxa h = (acceptedLists a p g taxa h).card := by
  sorry

theorem frame_trace_sum {n s : ℕ} (a : Taxon n) (p : Inputs n s) :
    countParents a p = ∑ g : Frame s, if goodFrame g then
      (acceptedLists a p g (List.ofFn id) (fun _ => (.empty, .empty))).card else 0 := by
  sorry

theorem accepted_edge_extends_iff {n s : ℕ} (a : Taxon n) (p : Inputs n s)
    (e : Encoding n s) (h : accepted a p e) (j : Fin s) (c : Vertex s)
    (hc : c ∈ edgeSet e.1) :
    extendsSplit (splitSide e c) (p j) ↔
      c ∈ pathEdges e.1 (e.1.ends j).1 (e.1.ends j).2 := by
  sorry

theorem goodFrame_paths_nonempty {s : ℕ} (g : Frame s) (hg : goodFrame g) (j : Fin s) :
    (pathEdges g (g.ends j).1 (g.ends j).2).Nonempty := by
  sorry

theorem accepted_decode_minimal {n s : ℕ} (a : Taxon n) (p : Inputs n s)
    (hp : properInputs p) (e : Encoding n s) (h : accepted a p e) : minimal a p (decode e) := by
  sorry

theorem accepted_splitSide_injOn {n s : ℕ} (a : Taxon n) (p : Inputs n s)
    (e : Encoding n s) (h : accepted a p e) :
    Set.InjOn (splitSide e) (edgeSet e.1 : Set (Vertex s)) := by
  sorry

end MinimalParents
