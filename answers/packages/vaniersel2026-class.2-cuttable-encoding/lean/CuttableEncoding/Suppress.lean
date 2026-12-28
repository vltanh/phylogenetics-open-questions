module

public import CuttableEncoding.ReductionDefs
public import CuttableEncoding.Assembly
public import CuttableEncoding.Renaming

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

lemma smooth_iso {V W X : Type} {K : Graph V} {J : Graph W} {l : X ↪ V} {m : X ↪ W}
    (h : SameCore K.Adj J.Adj l m) : Smooth.Same K l J m := by
  obtain ⟨e,link,hl⟩ := h
  have reverse (x y : W) : J.Adj x y ↔ K.Adj (e.symm x) (e.symm y) := by
    rw [link,e.apply_symm_apply,e.apply_symm_apply]
  have keep (x : V) : Smooth.Keep K l x ↔ Smooth.Keep J m (e x) := by
    have hmark : Marked l x ↔ Marked m (e x) := by
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i,(hl i).symm⟩
      rintro ⟨i,hi⟩
      exact ⟨i,e.injective ((hl i).trans hi)⟩
    have degree : Degree K.Adj x 2 ↔ Degree J.Adj (e x) 2 :=
      ⟨fun g => carry_degree e g link,fun g => by simpa using carry_degree e.symm g reverse⟩
    exact or_congr hmark (not_congr degree)
  let g := e.subtypeEquiv keep
  refine ⟨g,fun x y => ?_,fun i => Subtype.ext (hl i)⟩
  constructor
  · rintro ⟨ne,p⟩
    refine ⟨fun h => ne (g.injective h),?_⟩
    rcases p with p|⟨z,n,a,b⟩
    · exact Or.inl ((link _ _).mp p)
    exact Or.inr ⟨e z,mt (keep _).mpr n,(link _ _).mp a,(link _ _).mp b⟩
  rintro ⟨ne,p⟩
  refine ⟨fun h => ne (congrArg g h),?_⟩
  rcases p with p|⟨z,n,a,b⟩
  · exact Or.inl ((link _ _).mpr p)
  obtain ⟨t,rfl⟩ := e.surjective z
  exact Or.inr ⟨t,mt (keep _).mp n,(link _ _).mpr a,(link _ _).mpr b⟩

theorem smoothed_quarnet_encoding {B X N : Type} {D V W : B → Type}
    (S T : Skeleton X) (s : S.Valid) (t : T.Valid) (cards : S.Cards T)
    (F : ∀ i, Graph (V i)) (G : ∀ i, Graph (W i))
    (l : ∀ i, D i ↪ V i) (m : ∀ i, D i ↪ W i)
    (panels : ∀ i, PartCards (F i) (G i) (l i) (m i))
    (wiring : Skeleton X → Graph (Assemble.Bundle D N)) (taxa : X ↪ N) :
    Smooth.Same (Assemble.combine F l (wiring S)) (Assemble.labels V taxa)
      (Assemble.combine G m (wiring T)) (Assemble.labels W taxa) := by
  exact smooth_iso (normalized_quarnet_encoding S T s t cards F G l m panels wiring taxa)

theorem induced_quarnet_encoding {B X N : Type} {D V W : B → Type}
    (S T : Skeleton X) (s : S.Valid) (t : T.Valid) (u : S.Unit) (v : T.Unit)
    (agree : ∀ a b c d, S.Together a b c d ↔ T.Together a b c d)
    (F : ∀ i, Graph (V i)) (G : ∀ i, Graph (W i))
    (l : ∀ i, D i ↪ V i) (m : ∀ i, D i ↪ W i)
    (panels : ∀ i, PartCards (F i) (G i) (l i) (m i))
    (wiring : Skeleton X → Graph (Assemble.Bundle D N)) (taxa : X ↪ N) :
    Smooth.Same (Assemble.combine F l (wiring S)) (Assemble.labels V taxa)
      (Assemble.combine G m (wiring T)) (Assemble.labels W taxa) := by
  have cards : S.Cards T := by
    refine ⟨agree,?_,?_⟩
    · intro a b c P Q h j i k
      rw [u.1 P h.1 a i,v.1 Q j.1 a k]
    intro a b c d P Q R U h j m' n i k
    rw [u.2 P h.1 R m'.1 i,v.2 Q j.1 U n.1 k]
  exact smoothed_quarnet_encoding S T s t cards F G l m panels wiring taxa

end CuttableEncodingProof
