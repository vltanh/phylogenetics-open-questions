module

public import CuttableEncoding.PoleDefs
public import CuttableEncoding.TransferDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncoding

inductive PartCards : {D V W : Type} → Graph V → Graph W → (D ↪ V) → (D ↪ W) → Prop
  | cyclic {D X : Type} (f : D ≃ Option X) (P Q : Poles X) (cards : P.OpenCards Q) :
    PartCards (Poles.expand Poles.anchor P (Poles.uniqueTag X))
      (Poles.expand Poles.anchor Q (Poles.uniqueTag X))
      (f.toEmbedding.trans P.anchored) (f.toEmbedding.trans Q.anchored)
  | nonempty {D V W I : Type} [Fintype V] [Fintype W] [Fintype I]
      (K : Kernel V I) (J : Kernel W I) (P Q : Poles D) (tag : D → I)
      (cover : Function.Surjective tag) (p : K.Regular) (q : J.Attached)
      (cards : P.ClosedCards Q K J tag) :
    PartCards (Poles.expand K P tag) (Poles.expand J Q tag) (P.labels tag V) (Q.labels tag W)

namespace Assemble

variable {B X N : Type} {D V : B → Type}

abbrev Bundle {B : Type} (V : B → Type) (N : Type) := (Σ i : B, V i) ⊕ N

def vertex (i : B) (x : V i) : Bundle V N := .inl ⟨i,x⟩

def plug (port : ∀ b, D b ↪ V b) : Bundle D N → Bundle V N
  | .inl ⟨b,x⟩ => vertex b (port b x)
  | .inr n => .inr n

def labels (V : B → Type) (l : X ↪ N) : X ↪ Bundle V N :=
  ⟨fun x => .inr (l x),fun _ _ h => l.injective (Sum.inr.inj h)⟩

def combine (localGraph : ∀ b, Graph (V b)) (port : ∀ b, D b ↪ V b)
    (wiring : Graph (Bundle D N)) : Graph (Bundle V N) where
  Adj x y := x ≠ y ∧
    ((∃ (i : B) (u v : V i), x = vertex i u ∧ y = vertex i v ∧ (localGraph i).Adj u v) ∨
      ∃ a b, x = plug port a ∧ y = plug port b ∧ wiring.Adj a b)
  loopless _ e := e.1 rfl
  symmetric _ _ h := by
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with ⟨i,u,v,rfl,rfl,g⟩|⟨u,v,rfl,rfl,g⟩
    · exact Or.inl ⟨i,v,u,rfl,rfl,(localGraph i).symmetric g⟩
    exact Or.inr ⟨v,u,rfl,rfl,wiring.symmetric g⟩

end Assemble

end CuttableEncoding
