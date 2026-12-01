module
public import TrinetLocal.Results
public noncomputable section

namespace TrinetLocalChallenge
open TrinetLocal Filter

theorem projection {X Y Z : Taxa} {N A B : Net} (hn : valid X N)
    (ha : restriction N Y A) (hb : restriction A Z B) : restriction N Z B := by
  exact TrinetLocal.projection hn ha hb

theorem local_exists {X : Taxa} {C : List Net} (h : profile X C) :
    ∃ N, builds X C X N := by
  exact TrinetLocal.local_exists h

theorem local_preserves {X : Taxa} {C : List Net} (h : profile X C)
    {N : Net} (hb : builds X C X N) : valid X N ∧ containsLocks X C N := by
  exact TrinetLocal.local_preserves h hb

theorem local_unanimous {X : Taxa} {C : List Net} (h : profile X C) {N T : Net}
    (ht : shared C X T) (hn : builds X C X N) : iso N T := by
  exact TrinetLocal.local_unanimous h ht hn

theorem tree_build {X : Taxa} {C : List Net} (h : profile X C)
    (ht : ∀ A ∈ C, rank A=0) (N : Net) : builds X C X N ↔ aho C X N := by
  exact TrinetLocal.tree_build h ht N

theorem minimum_tree {X : Taxa} {C : List Net} (h : profile X C) (hx : 3≤X.card)
    (ht : ∀ A ∈ C, rank A=0) (N : Net) : optimal X C false N ↔ minILC X C N := by
  exact TrinetLocal.minimum_tree h hx ht N

theorem bounded_extra {X : Taxa} {C : List Net} (h : profile X C) (hx : 3≤X.card)
    (fixStars : Bool) :
    (∃ N, optimal X C fixStars N) ∧
    ∀ N, optimal X C fixStars N → strictExtras X C N ≤ (free X C true).card := by
  exact TrinetLocal.bounded_extra h hx fixStars

theorem finite_tables {X : Taxa} {C : List Net} (h : profile X C) (hx : 3≤X.card)
    (fixStars : Bool) :
    ∃ f : Net → Fin (free X C fixStars).card → Fin 84,
      ∀ A B, admissible X C fixStars A → admissible X C fixStars B → f A=f B → iso A B := by
  exact TrinetLocal.finite_tables h hx fixStars

end TrinetLocalChallenge
