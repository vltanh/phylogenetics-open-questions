module
public import TripletWidth.Results
public section

namespace TripletWidthChallenge
open TripletWidth

theorem width_dichotomy (X : Taxa) (T : Profile) (moral base : Bool)
    (hx : 2 ≤ X.card) (ht : WellFormed X T) (k : Nat) :
    Attains X T moral base k ↔ 2 ≤ k ∨ (1 ≤ k ∧ TreeCompatible X T) :=
  TripletWidth.width_dichotomy X T moral base hx ht k

theorem universal_widths (X : Taxa) (T : Profile) (hx : 3 ≤ X.card) (ht : Full X T) :
    ∃ N D P, Fits N X T ∧ TreeBased N X ∧ D.valid N true 2 ∧ P.valid N true 3 ∧
      (∀ i < P.count, 0 < i → P.parent i = i - 1) ∧
      N.vertices.card = 4 * X.card - 3 ∧ N.arcs.card = 5 * (X.card - 1) ∧
      N.levelAtMost (X.card - 1) :=
  TripletWidth.universal_widths X T hx ht

theorem full_rank_separation (X : Taxa) (T : Profile) (hx : 3 ≤ X.card) (ht : Full X T)
    (N : Network) (hn : Fits N X T) (k : Nat) (hk : N.levelAtMost k) :
    X.card - 1 ≤ k :=
  TripletWidth.full_rank_separation X T hx ht N hn k hk

end TripletWidthChallenge
