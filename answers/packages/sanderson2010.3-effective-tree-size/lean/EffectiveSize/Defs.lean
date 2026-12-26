module
public import Mathlib

@[expose] public section
namespace EffectiveSize

variable {V : Type*} [DecidableEq V]

abbrev Taxon (V : Type*) := V ⊕ Fin 3

def embed : V ↪ Taxon V := ⟨Sum.inl,Sum.inl_injective⟩

def anchor : Fin 3 ↪ Taxon V := ⟨Sum.inr,Sum.inr_injective⟩

def anchors : Finset (Taxon V) := Finset.univ.map anchor

def extended (C : Finset V) : Finset (Taxon V) := C.map embed ∪ anchors

def original [Fintype V] (S : Finset (Taxon V)) : Finset V :=
  Finset.univ.filter (fun x => Sum.inl x ∈ S)

def Compatible (G : SimpleGraph V) : Taxon V → Taxon V → Prop
  | .inl x,.inl y => G.Adj x y
  | _,_ => True

def PairwiseCompatible (G : SimpleGraph V) (S : Finset (Taxon V)) : Prop :=
  (S : Set (Taxon V)).Pairwise (Compatible G)

def repair (x y : V) : Finset (Taxon V) :=
  {Sum.inl x,Sum.inl y,Sum.inr (0:Fin 3),Sum.inr (1:Fin 3)}

def readQuartet (x y : V) : Finset (Taxon V) :=
  {Sum.inl x,Sum.inl y,Sum.inr (1:Fin 3),Sum.inr (2:Fin 3)}

def Coverage (G : SimpleGraph V) (L : Finset (Taxon V)) : Prop :=
  L.card=4 ∧ (PairwiseCompatible G L ∨ ∃ x y, L=repair x y)

/-- Decisiveness using the four-way partition criterion. The witnesses
give one original taxon from each of the four nonempty blocks. -/
def Decisive (cover : Finset (Taxon V) → Prop) (S : Finset (Taxon V)) : Prop :=
  ∀ f : Taxon V → Fin 4, (∀ i, ∃ x∈S, f x=i) →
    ∃ rep : Fin 4 → Taxon V, (∀ i, rep i∈S ∧ f (rep i)=i) ∧ cover (Finset.univ.image rep)

def PairsCovered (cover : Finset (Taxon V) → Prop) : Prop :=
  ∀ x y : Taxon V, x≠y → ∃ L, cover L ∧ x∈L ∧ y∈L

def Clique (G : SimpleGraph V) (C : Finset V) : Prop := (C : Set V).Pairwise G.Adj

end EffectiveSize
