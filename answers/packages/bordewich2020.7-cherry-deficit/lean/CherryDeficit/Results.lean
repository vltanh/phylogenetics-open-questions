module
public import CherryDeficit.Defs
public noncomputable section

namespace CherryDeficit

theorem normalize {X : Finset ℕ} (hn : 2 ≤ X.card) {N : Network} (hN : TreeChild X N) :
    ∃ D, Valid X D ∧ ∀ t, Displays X N t → DiagramDisplays D t := by
  -- Wu and Zhang, Lemma 3.6. Split each multileaf component into leaf paths.
  sorry

theorem expand {X : Finset ℕ} (hn : 2 ≤ X.card) {D : Diagram} (hD : Valid X D) :
    ∃ N, TreeChild X N ∧ ∀ t, DiagramDisplays D t ↔ Displays X N t := by
  -- Expand slots as distinct tree vertices and insert the nonroot reticulations.
  sorry

theorem cherry_criterion {X : Finset ℕ} {F : Finset Edge}
    (hn : 2 ≤ X.card) (hF : SimpleOn X F) : Covered X F ↔ Degenerate X F := by
  -- In component order put ordinary slots in descending receiver order;
  -- taxon 2 uses the two ends of the first path.
  sorry

theorem cherry_count {X : Finset ℕ} {F : Finset Edge}
    (hn : 2 ≤ X.card) (hF : SimpleOn X F) (h : Covered X F) :
    F.card ≤ 2*X.card-3 := by
  -- Count at most 0,1,2,...,2 earlier neighbours.
  sorry

theorem lineage_iff {X : Finset ℕ} {D : Diagram} {t : Tree}
    (hn : 2 ≤ X.card) (hD : Valid X D) (ht : On X t) :
    DiagramDisplays D t ↔ Matches D t := by
  -- Trace the continuing path to its minimum taxon in each branching subtree.
  sorry

theorem stage_iff (words : List (List ℕ)) (slots : List ℕ)
    (hwords : ∀ w ∈ words, w.Nodup) (hc : ∀ v ∈ slots, slots.count v ≤ 2) :
    StageWitness words slots ↔ ∃ s, s.Perm slots ∧ ∀ w ∈ words, w.Sublist s := by
  -- Sort singleton slots in each even gap and place the private slots between gaps.
  sorry

theorem orientation_unique {X : Finset ℕ} {D E : Diagram} (hD : Valid X D) (hE : Valid X E)
    (hroot : D.order.head? = E.order.head?) (h : (diagramEdges D).Perm (diagramEdges E)) :
    ∀ u ∈ X, ∀ v ∈ X, (D.slots u).count v = (E.slots u).count v := by
  -- Every zero-residual-indegree vertex forces all its incident orientations.
  sorry

theorem deficit_iff {X : Finset ℕ} {P : List Tree}
    (hn : 2 ≤ X.card) (ht : ∀ t ∈ P, On X t) :
    CoDisplay X P ↔ ∃ (extra : List Edge) (D : Diagram),
      extra.length = 2*(X.card-1) - (needs P).card ∧ Candidate X P D extra := by
  -- Each required cherry consumes one component arc; enumerate all remaining occurrences.
  sorry

theorem completion_count (pairs d : ℕ) (hp : 0 < pairs) :
    Nat.multichoose pairs (d+1) = Nat.choose (pairs+d) (d+1) := by
  rw [Nat.multichoose_eq]
  congr 1 <;> omega

end CherryDeficit
