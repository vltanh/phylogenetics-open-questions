module

public import DirectRF.OVDefs
public import DirectRF.Distance

@[expose] public section

namespace DirectRF

open Relation TestVertex

theorem test_path {I J D : Type} (left : I → D → Bool) (right : J → D → Bool) (i : I) (j : J) :
    ReflTransGen (TestArc left right) (row i) (leaf j) ↔
      ∃ k, left i k = true ∧ right j k = true := by
  have never : ¬ ReflTransGen (TestArc left right) (row i) origin := by
    intro h
    rcases h.cases_tail with e|⟨_,_,a⟩
    · cases e
    · cases a
  constructor
  · intro h
    rcases h.cases_tail with e|⟨w,p,a⟩
    · cases e
    cases a with
    | leafTop => exact (never p).elim
    | send k _ y _ =>
      rcases p.cases_tail with e|⟨v,q,b⟩
      · cases e
      cases b with
      | use u _ x _ =>
        rcases q.cases_tail with e|⟨_,t,d⟩
        · cases e
          exact ⟨k,x,y⟩
        · cases d
          exact (never t).elim
  · rintro ⟨k,x,y⟩
    exact (ReflTransGen.single (TestArc.use i k x ⟨j,y⟩)).tail (.send k j y ⟨i,x⟩)

theorem test_orthogonal {I J D : Type} (left : I → D → Bool) (right : J → D → Bool) :
    (∃ i j, ∀ k, left i k = false ∨ right j k = false) ↔ ¬ ∀ i, FullRow left right i := by
  apply orthogonal
  intro i
  constructor
  · exact fun h j => (test_path left right i j).mp (h.2.2 j)
  · intro h
    exact ⟨.single (.rowGuard i), .single (.rowSpare i),fun j =>
      (test_path left right i j).mpr (h j)⟩

end DirectRF
