module
public import CrossingDeletion.Results
public section

namespace CrossingDeletionChallenge
open CrossingDeletion

theorem crossing_obstruction (s t : Word) (ka kb : ℕ) (x : Conflict) (ps : List Pair)
    (hs : Valid s) (ht : Valid t) (hn : Nested t) (hx : Crosses s x)
    (hp : Alignment s t ps ka kb) :
    ∃ i ∈ x.ends, i ∉ ps.map Prod.fst :=
  CrossingDeletion.crossing_obstruction s t ka kb x ps hs ht hn hx hp

theorem mixed_correct (oracle : Oracle)
    (base : ∀ a b k l, Valid a → Valid b → Nested a → Nested b →
      (oracle a b k l ↔ Feasible a b k l))
    (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) (hn : Nested t) :
    mixed oracle t kb ka s ↔ Feasible s t ka kb :=
  CrossingDeletion.mixed_correct oracle base s t ka kb hs ht hn

theorem nested_leaf_charge (s : Word) (ka kb : ℕ) :
    leafCharge kb ka s ≤ 4^ka * 3^kb :=
  CrossingDeletion.nested_leaf_charge s ka kb

theorem choice_count (s t : Word) (ka kb : ℕ) (e : Pair)
    (hs : Valid s) (ht : Valid t) (hl : e.1 ∈ t.pos) (hr : e.2 ∈ t.pos) (he : t.arc e.1 e.2) :
    (Choices s t ka kb e).length ≤ ka + kb + 3 :=
  CrossingDeletion.choice_count s t ka kb e hs ht hl hr he

theorem cover_reduction (oracle : Oracle)
    (base : ∀ a b k l, Valid a → Valid b → Nested a → Nested b →
      (oracle a b k l ↔ Feasible a b k l))
    (s t : Word) (ka kb : ℕ) (edges : List Pair)
    (hs : Valid s) (ht : Valid t) (hc : Cover t edges) :
    Feasible s t ka kb ↔ ∃ picks : List (Pair × Choice),
      picks.map Prod.fst = edges ∧ Specification s t ka kb picks ∧
      Reduced oracle s t ka kb picks :=
  CrossingDeletion.cover_reduction oracle base s t ka kb edges hs ht hc

end CrossingDeletionChallenge
