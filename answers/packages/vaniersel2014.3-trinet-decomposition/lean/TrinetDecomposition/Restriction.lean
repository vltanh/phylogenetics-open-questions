module

public import TrinetDecomposition.Model

@[expose] public section

namespace TrinetDecomposition

open Relation

variable {V : Type}

private theorem hull_walk {edge : V → V → Prop} {entry u v x : V} {selected : Set V}
    (hentry : ReflTransGen edge entry u) (hwalk : ReflTransGen edge u v)
    (hterminal : ReflTransGen edge v x) (hx : x ∈ selected) :
    ReflTransGen (pathHull edge entry selected) u v := by
  induction hwalk with
  | refl => exact .refl
  | tail hprev hlast ih =>
    exact (ih (.head hlast hterminal)).tail
      ⟨hlast, hentry.trans hprev, x, hx, hterminal⟩

theorem nested_path_hull (edge : V → V → Prop) (outer inner : V) (large small : Set V)
    (hentry : ReflTransGen edge outer inner) (hselected : small ⊆ large) :
    pathHull (pathHull edge outer large) inner small = pathHull edge inner small := by
  ext u v
  constructor
  · rintro ⟨huv, hprefix, x, hx, hsuffix⟩
    have hle : pathHull edge outer large ≤ edge := fun _ _ h => h.1
    exact ⟨huv.1, ReflTransGen.mono hle _ _ hprefix, x, hx, ReflTransGen.mono hle _ _ hsuffix⟩
  · rintro ⟨huv, hprefix, x, hx, hsuffix⟩
    have houter := hentry.trans hprefix
    have hlarge := hselected hx
    refine ⟨⟨huv, houter, x, hlarge, hsuffix⟩, ?_, x, hx, ?_⟩
    · exact hull_walk hentry hprefix (.head huv hsuffix) hlarge
    · exact hull_walk (houter.tail huv) hsuffix .refl hlarge

end TrinetDecomposition
