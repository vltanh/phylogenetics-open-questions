module
public import TrinetLocal.Results

public section

namespace TrinetLocalChallenge

open TrinetLocal

theorem unanimous_local {X : Taxa} {C : List Net} {A N T : Net}
    (ha : A ∈ C) (ht : shared C X T) (hn : builds X C X N)
    (unique : ∀ U V, restriction A X U → restriction A X V → iso U V) :
    iso N T :=
  TrinetLocal.unanimous_local ha ht hn unique

theorem input_admissible {X : Taxa} {C : List Net} (h : profile X C)
    {A : Net} (ha : A ∈ C) (least : ∀ B ∈ C, rank A ≤ rank B) (fixStars : Bool) :
    admissible X C fixStars A :=
  TrinetLocal.input_admissible h ha least fixStars

theorem optimal_exists {X : Taxa} {C : List Net} (h : profile X C) (fixStars : Bool) :
    ∃ N, optimal X C fixStars N :=
  TrinetLocal.optimal_exists h fixStars

theorem optimal_extras_le_disputed {X : Taxa} {C : List Net} (h : profile X C)
    (starStatus : ∀ A ∈ C, ∀ Y ∈ triples X, ∀ U V,
      restriction A Y U → restriction A Y V → (star U ↔ star V))
    {fixStars : Bool} {N : Net} (hn : optimal X C fixStars N) :
    strictExtras X C N ≤ (free X C true).card :=
  TrinetLocal.optimal_extras_le_disputed h starStatus hn

theorem resolvedCount_eq_extras_add_locks {X : Taxa} {C : List Net} {N : Net}
    (preserves : containsLocks X C N) :
    resolvedCount X N = strictExtras X C N + lockedCount X C :=
  TrinetLocal.resolvedCount_eq_extras_add_locks preserves

theorem minimum_tree_of_feasible_equivalence {X : Taxa} {C : List Net} {N : Net}
    (feasible : ∀ A, admissible X C false A ↔ localTree X C A) :
    optimal X C false N ↔ minILC X C N :=
  TrinetLocal.minimum_tree_of_feasible_equivalence feasible

theorem finite_tables_of_encoding {X : Taxa} {C : List Net} {fixStars : Bool}
    (encode : Net → Taxa → Fin 84)
    (agrees : ∀ A B Y t, restriction A Y t → restriction B Y t → encode A Y = encode B Y)
    (determines : ∀ A B, valid X A → valid X B →
      (∀ Y ∈ triples X, encode A Y = encode B Y) → iso A B) :
    ∃ f : Net → Fin (free X C fixStars).card → Fin 84,
      ∀ A B, admissible X C fixStars A → admissible X C fixStars B → f A = f B → iso A B :=
  TrinetLocal.finite_tables_of_encoding encode agrees determines

end TrinetLocalChallenge
