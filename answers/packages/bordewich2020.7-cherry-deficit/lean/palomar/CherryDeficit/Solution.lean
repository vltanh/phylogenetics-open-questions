module
public import CherryDeficit.Results
public noncomputable section

namespace CherryDeficitChallenge
open CherryDeficit

theorem normalize {X : Finset ℕ} (hn : 2 ≤ X.card) {N : Network} (hN : TreeChild X N) :
    ∃ D, Valid X D ∧ ∀ t, Displays X N t → DiagramDisplays D t := by
  exact CherryDeficit.normalize hn hN

theorem expand {X : Finset ℕ} (hn : 2 ≤ X.card) {D : Diagram} (hD : Valid X D) :
    ∃ N, TreeChild X N ∧ ∀ t, DiagramDisplays D t ↔ Displays X N t := by
  exact CherryDeficit.expand hn hD

theorem cherry_criterion {X : Finset ℕ} {F : Finset Edge}
    (hn : 2 ≤ X.card) (hF : SimpleOn X F) : Covered X F ↔ Degenerate X F := by
  exact CherryDeficit.cherry_criterion hn hF

theorem cherry_count {X : Finset ℕ} {F : Finset Edge}
    (hn : 2 ≤ X.card) (hF : SimpleOn X F) (h : Covered X F) :
    F.card ≤ 2*X.card-3 := by
  exact CherryDeficit.cherry_count hn hF h

theorem lineage_iff {X : Finset ℕ} {D : Diagram} {t : Tree}
    (hn : 2 ≤ X.card) (hD : Valid X D) (ht : On X t) :
    DiagramDisplays D t ↔ Matches D t := by
  exact CherryDeficit.lineage_iff hn hD ht

theorem stage_iff (words : List (List ℕ)) (slots : List ℕ)
    (hwords : ∀ w ∈ words, w.Nodup) (hc : ∀ v ∈ slots, slots.count v ≤ 2) :
    StageWitness words slots ↔ ∃ s, s.Perm slots ∧ ∀ w ∈ words, w.Sublist s := by
  exact CherryDeficit.stage_iff words slots hwords hc

theorem orientation_unique {X : Finset ℕ} {D E : Diagram} (hD : Valid X D) (hE : Valid X E)
    (hroot : D.order.head? = E.order.head?) (h : (diagramEdges D).Perm (diagramEdges E)) :
    ∀ u ∈ X, ∀ v ∈ X, (D.slots u).count v = (E.slots u).count v := by
  exact CherryDeficit.orientation_unique hD hE hroot h

theorem deficit_iff {X : Finset ℕ} {P : List Tree}
    (hn : 2 ≤ X.card) (ht : ∀ t ∈ P, On X t) :
    CoDisplay X P ↔ ∃ (extra : List Edge) (D : Diagram),
      extra.length = 2*(X.card-1) - (needs P).card ∧ Candidate X P D extra := by
  exact CherryDeficit.deficit_iff hn ht

theorem completion_count (pairs d : ℕ) (hp : 0 < pairs) :
    Nat.multichoose pairs (d+1) = Nat.choose (pairs+d) (d+1) := by
  exact CherryDeficit.completion_count pairs d hp

end CherryDeficitChallenge
