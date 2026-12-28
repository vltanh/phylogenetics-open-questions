module

public import CuttableEncoding.Poles
public import CuttableEncoding.ClosedWord
public import CuttableEncoding.Skeleton

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

theorem closed_blob_encoding {V W I X : Type} [Fintype V] [Fintype W] [Fintype I]
    (K : Kernel V I) (J : Kernel W I) (P Q : Poles X) (tag : X → I)
    (cover : Function.Surjective tag) (p : K.Regular) (q : J.Regular)
    (h : P.ClosedCards Q K J tag) :
    SameCore (Poles.expand K P tag).Adj (Poles.expand J Q tag).Adj
      (P.labels tag V) (Q.labels tag W) := by
  obtain ⟨e,f,h1,h2,h3⟩ := decorated_kernel_encoding K J P Q tag cover p q h
  let a : Expand.Fit K J P Q tag e f := ⟨h1,h2,h3⟩
  exact ⟨a.equiv,a.maps,fun _ => rfl⟩

theorem open_blob_encoding {X : Type} (P Q : Poles X) (h : P.OpenCards Q) :
    SameCore (Poles.expand Poles.anchor P (Poles.uniqueTag X)).Adj
      (Poles.expand Poles.anchor Q (Poles.uniqueTag X)).Adj P.anchored Q.anchored := by
  obtain ⟨s,hs⟩ := open_pole_encoding P Q h
  let a : Expand.Fit Poles.anchor Poles.anchor P Q (Poles.uniqueTag X)
      (Equiv.refl _) (fun _ => s) := ⟨fun _ _ => Iff.rfl,fun _ _ => rfl,fun x y _ => hs x y⟩
  exact ⟨a.equiv,a.maps,by rintro (_|x) <;> rfl⟩

end CuttableEncodingProof
