module
public import Mathlib

/-! # The complexity of effective tree size

A pattern is decisive on S if every colouring of S that uses all four colours
has four differently coloured taxa together in a locus. This is the four-way
partition property of Steel and Sanderson. The augmented taxa consist of the
vertices of a nonempty finite simple graph and three new anchors. Its loci are
the pairwise compatible four-sets plus all sets of two graph vertices with
the first two anchors. In a compatible pair involving two original vertices,
the corresponding graph edge is present. The conclusions give the effective
tree size, characterize large decisive subsets and recover the original
graph and sufficiently large cliques by finite operations.
-/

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

namespace EffectiveSizeChallenge
open EffectiveSize
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

theorem large_decisive_iff (S : Finset (Taxon V)) (hn : 5≤S.card) :
    Decisive (Coverage G) S ↔ PairwiseCompatible G S := by
  sorry

theorem four_exact (cover : Finset (Taxon V) → Prop) (S : Finset (Taxon V)) (card : S.card=4) :
    Decisive cover S ↔ cover S := by
  sorry

theorem exact_value [Fintype V] [Nonempty V] (omegaG : ℕ)
    (optimal : IsGreatest {k : ℕ | ∃ C : Finset V, Clique G C ∧ C.card=k} omegaG) :
    IsGreatest {s : ℕ | ∃ S : Finset (Taxon V), Decisive (Coverage G) S ∧ S.card=s}
      (omegaG+3) ∧ PairsCovered (Coverage G) := by
  sorry

theorem all_largest [Fintype V] [Nonempty V] (omegaG : ℕ) (big : 2≤omegaG)
    (optimal : IsGreatest {k : ℕ | ∃ C : Finset V, Clique G C ∧ C.card=k} omegaG)
    (S : Finset (Taxon V)) :
    (Decisive (Coverage G) S ∧ S.card=omegaG+3) ↔
    ∃ C : Finset V, Clique G C ∧ C.card=omegaG ∧ S=extended C := by
  sorry

theorem read_edge (x y : V) (ne : x≠y) : Coverage G (readQuartet x y) ↔ G.Adj x y := by
  sorry

theorem extract_ratio [Fintype V] [Nonempty V] (S : Finset (Taxon V))
    (d : Decisive (Coverage G) S) :
    ∃ C : Finset V, Clique G C ∧ S.card≤C.card+3 ∧ S.card≤4*C.card := by
  sorry

theorem threshold [Fintype V] [Nonempty V] (k : ℕ) :
    (∃ C : Finset V, Clique G C ∧ k≤C.card) ↔
    (∃ S : Finset (Taxon V), Decisive (Coverage G) S ∧ k+3≤S.card) := by
  sorry

end EffectiveSizeChallenge
