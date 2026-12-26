module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Find

@[expose] public section

universe uV uE uX uS

namespace LikelihoodFaces

variable {V : Type uV} {E : Type uE} {X : Type uX} {S : Type uS}
  [Fintype E] [DecidableEq E] [Fintype X]

/-- A finite graph with distinguished observed vertices. Parallel edges are allowed. -/
structure ObservedGraph (V : Type uV) (E : Type uE) (X : Type uX) where
  left : E → V
  right : E → V
  leaf : X ↪ V

/-- Adjacency after deleting the edge set `D`. -/
def KeptAdj (G : ObservedGraph V E X) (D : Finset E) (a b : V) : Prop :=
  ∃ e, e ∉ D ∧ ((G.left e = a ∧ G.right e = b) ∨ (G.left e = b ∧ G.right e = a))

/-- Components of the retained graph, restricted to observed vertices. -/
def leafSetoid (G : ObservedGraph V E X) (D : Finset E) : Setoid X where
  r x y := Relation.EqvGen (KeptAdj G D) (G.leaf x) (G.leaf y)
  iseqv := ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h k => .trans _ _ _ h k⟩

/-- Number of components containing at least one observation. -/
noncomputable def blocks (G : ObservedGraph V E X) (D : Finset E) : ℕ :=
  by classical exact Fintype.card (Quotient (leafSetoid G D))

/-- Every retained component has a single observed state. -/
def Compatible (G : ObservedGraph V E X) (χ : X → S) (D : Finset E) : Prop :=
  ∀ x y, (leafSetoid G D).r x y → χ x = χ y

lemma relation_antitone (G : ObservedGraph V E X) {A B : Finset E} (h : A ⊆ B)
    {x y : X} (hxy : (leafSetoid G B).r x y) : (leafSetoid G A).r x y := by
  apply Relation.EqvGen.mono (r := KeptAdj G B) (p := KeptAdj G A) _ _ _ hxy
  intro a b hab
  obtain ⟨e, he, hends⟩ := hab
  exact ⟨e, fun hmem => he (h hmem), hends⟩

lemma compatible_mono (G : ObservedGraph V E X) (χ : X → S) {A B : Finset E}
    (h : A ⊆ B) (hA : Compatible G χ A) : Compatible G χ B := by
  intro x y hxy
  exact hA x y (relation_antitone G h hxy)

lemma blocks_mono (G : ObservedGraph V E X) {A B : Finset E} (h : A ⊆ B) :
    blocks G A ≤ blocks G B := by
  classical
  let f : Quotient (leafSetoid G B) → Quotient (leafSetoid G A) :=
    Quotient.map id (fun _ _ hxy => relation_antitone G h hxy)
  apply Fintype.card_le_of_surjective f
  intro z
  induction z using Quotient.inductionOn with
  | h x => exact ⟨Quotient.mk _ x, rfl⟩

lemma compatible_univ (G : ObservedGraph V E X) (χ : X → S) :
    Compatible G χ Finset.univ := by
  intro x y hxy
  have hall : ∀ {a b : V}, Relation.EqvGen (KeptAdj G Finset.univ) a b → a = b := by
    intro a b hab
    induction hab with
    | rel a b hab => obtain ⟨e, he, _⟩ := hab; exact (he (Finset.mem_univ e)).elim
    | refl a => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ihab ihbc => exact ihab.trans ihbc
  exact congrArg χ (G.leaf.injective (hall hxy))

lemma exists_compatible_blocks (G : ObservedGraph V E X) (χ : X → S) :
    ∃ k : ℕ, ∃ D : Finset E, Compatible G χ D ∧ blocks G D = k :=
  ⟨blocks G Finset.univ, Finset.univ, compatible_univ G χ, rfl⟩

/-- Minimum number of observed components in a compatible edge deletion. -/
noncomputable def minBlocks (G : ObservedGraph V E X) (χ : X → S) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) (exists_compatible_blocks G χ)

lemma minBlocks_le (G : ObservedGraph V E X) (χ : X → S) {D : Finset E}
    (hD : Compatible G χ D) : minBlocks G χ ≤ blocks G D :=
  @Nat.find_min' _ (fun _ => Classical.propDecidable _)
    (exists_compatible_blocks G χ) _ ⟨D, hD, rfl⟩

lemma minBlocks_attained (G : ObservedGraph V E X) (χ : X → S) :
    ∃ D : Finset E, Compatible G χ D ∧ blocks G D = minBlocks G χ :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) (exists_compatible_blocks G χ)


end LikelihoodFaces
