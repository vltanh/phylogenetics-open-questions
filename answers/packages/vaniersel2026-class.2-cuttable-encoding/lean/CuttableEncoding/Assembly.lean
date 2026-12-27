module

public import CuttableEncoding.Quarnet
public import CuttableEncoding.Transfer
public import CuttableEncoding.JoinDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

open Assemble

namespace Gluing

lemma placements {V W I X : Type}
    {K : Kernel V I} {J : Kernel W I} {P Q : Poles X} {tag : X → I}
    (surj : Function.Surjective tag) (h : P.ClosedCards Q K J tag) :
    K.Reads J (fun _ => False) := by
  intro a b c d
  obtain ⟨i,rfl⟩ := surj a
  obtain ⟨j,rfl⟩ := surj b
  obtain ⟨k,rfl⟩ := surj c
  obtain ⟨l,rfl⟩ := surj d
  obtain ⟨e,f,g,r,_⟩ := h i j k l
  exact ⟨e,f,g,r i (by simp),r j (by simp),r k (by simp),r l (by simp),
    fun _ u => u.elim,fun _ u => u.elim⟩

lemma part {D U Z : Type} {G : Graph U} {H : Graph Z} {l : D ↪ U} {m : D ↪ Z}
    (p : PartCards G H l m) : SameCore G.Adj H.Adj l m := by
  cases p with
  | cyclic f P Q p =>
    obtain ⟨e,h,j⟩ := open_blob_encoding P Q p
    exact ⟨e,h,fun a => j (f a)⟩
  | nonempty K J P Q t r h g p =>
    have ok := forest_transfer K J _ h g (placements r p)
    exact closed_blob_encoding K J P Q t r h ok p

variable {B X N : Type} {D V W : B → Type}
  {F : ∀ i, Graph (V i)} {G : ∀ i, Graph (W i)}
  {l : ∀ i, D i ↪ V i} {m : ∀ i, D i ↪ W i}
  {wiring : Graph (Bundle D N)}

def over (e : ∀ i, V i ≃ W i) : Bundle V N ≃ Bundle W N :=
  Equiv.sumCongr (Equiv.sigmaCongrRight e) (Equiv.refl _)

lemma move (e : ∀ i, V i ≃ W i) (mark : ∀ i x, e i (l i x) = m i x) (x : Bundle D N) :
    over e (plug l x) = plug m x := by
  rcases x with ⟨i,u⟩|v
  · exact congrArg (vertex i) (mark _ _)
  rfl

lemma step (e : ∀ i, V i ≃ W i)
    (eq : ∀ i x y, (F i).Adj x y ↔ (G i).Adj (e i x) (e i y))
    (mark : ∀ i x, e i (l i x) = m i x) {x y : Bundle V N}
    (h : (combine F l wiring).Adj x y) :
    (combine G m wiring).Adj (over e x) (over e y) := by
  refine ⟨fun g => h.1 ((over e).injective g),?_⟩
  rcases h.2 with ⟨i,a,b,rfl,rfl,g⟩|⟨a,b,rfl,rfl,g⟩
  · exact Or.inl ⟨i,_,_,rfl,rfl,(eq i _ _).mp g⟩
  exact Or.inr ⟨_,_,move e mark a,move e mark b,g⟩

lemma glue (wiring : Graph (Bundle D N)) (taxa : X ↪ N)
    (h : ∀ i, SameCore (F i).Adj (G i).Adj (l i) (m i)) :
    SameCore (combine F l wiring).Adj (combine G m wiring).Adj (labels V taxa) (labels W taxa) := by
  choose e eq mark using h
  refine ⟨over e,fun x y => ⟨step e eq mark,fun h => ?_⟩,fun _ => rfl⟩
  let inv := fun i => (e i).symm
  have back (i) (a : D i) : inv i (m i a) = l i a := by simp [inv,←mark]
  have reverse (i) (u v : W i) : (G i).Adj u v ↔ (F i).Adj (inv i u) (inv i v) := by
    rw [eq]
    simp [inv]
  have g : (combine F l wiring).Adj ((over e).symm (over e x)) ((over e).symm (over e y)) :=
    step inv reverse back h
  simpa using g

end Gluing

theorem normalized_quarnet_encoding {B X N : Type} {D V W : B → Type}
    (S T : Skeleton X) (s : S.Valid) (t : T.Valid) (cards : S.Cards T)
    (F : ∀ i, Graph (V i)) (G : ∀ i, Graph (W i))
    (l : ∀ i, D i ↪ V i) (m : ∀ i, D i ↪ W i)
    (panels : ∀ i, PartCards (F i) (G i) (l i) (m i))
    (wiring : Skeleton X → Graph (Assemble.Bundle D N)) (taxa : X ↪ N) :
    SameCore (Assemble.combine F l (wiring S)).Adj (Assemble.combine G m (wiring T)).Adj
      (Assemble.labels V taxa) (Assemble.labels W taxa) := by
  rw [skeleton_encoding S T s t cards]
  exact Gluing.glue _ _ (fun i => Gluing.part (panels i))

end CuttableEncodingProof
