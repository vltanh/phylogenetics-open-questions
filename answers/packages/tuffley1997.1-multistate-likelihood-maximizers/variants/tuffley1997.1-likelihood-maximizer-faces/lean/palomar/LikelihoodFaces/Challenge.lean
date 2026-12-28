module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section

universe uV uE uX uS

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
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

/-- Edge cut probabilities are in the closed unit cube. -/
def InCube (q : E → ℝ) : Prop := ∀ e, 0 ≤ q e ∧ q e ≤ 1

/-- Edges deleted with certainty. -/
noncomputable def forced (q : E → ℝ) : Finset E :=
  Finset.univ.filter (fun e => q e = 1)

/-- Edges deleted with positive probability. -/
noncomputable def possible (q : E → ℝ) : Finset E :=
  Finset.univ.filter (fun e => 0 < q e)

/-- Probability of exactly the deletion set D. -/
noncomputable def weight (q : E → ℝ) (D : Finset E) : ℝ :=
  (∏ e ∈ D, q e) * ∏ e ∈ Dᶜ, (1 - q e)

/-- Conditional probability of the observed character after fixing the cut set. -/
noncomputable def vertexValue {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r)
    (D : Finset E) : ℝ :=
  by classical exact if Compatible G χ D then (r : ℝ)⁻¹ ^ blocks G D else 0

/-- Uniform finite random-cluster likelihood. -/
noncomputable def likelihood {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r)
    (q : E → ℝ) : ℝ :=
  ∑ D : Finset E, weight q D * vertexValue G χ D

/-- The maximum likelihood value. -/
noncomputable def optimum {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r) : ℝ :=
  (r : ℝ)⁻¹ ^ minBlocks G χ

/-- Closed coordinate face: fixed-one edges D, fixed-zero edges outside A. -/
def InFace (D A : Finset E) (q : E → ℝ) : Prop :=
  InCube q ∧ (∀ e ∈ D, q e = 1) ∧ (∀ e, e ∉ A → q e = 0)

end LikelihoodFaces
-- END SHARED DEFINITIONS

namespace LikelihoodFacesChallenge
open LikelihoodFaces
variable {V : Type uV} {E : Type uE} {X : Type uX}
  [Fintype E] [DecidableEq E] [Fintype X]

theorem global_maximizer_iff {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) :
    (∀ p : E → ℝ, InCube p → likelihood G χ p ≤ likelihood G χ q) ↔
      Compatible G χ (forced q) ∧ blocks G (possible q) = minBlocks G χ := by
  sorry

theorem optimum_attained {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X) (χ : X → Fin r) :
    ∃ q : E → ℝ, InCube q ∧ likelihood G χ q = optimum G χ := by
  sorry

theorem maximizer_faces_iff {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) :
    likelihood G χ q = optimum G χ ↔
      ∃ D A : Finset E, D ⊆ A ∧ Compatible G χ D ∧
        blocks G A = minBlocks G χ ∧ InFace D A q := by
  sorry

theorem deficit_identity {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r) (q : E → ℝ) :
    optimum G χ - likelihood G χ q =
      ∑ D : Finset E, weight q D * (optimum G χ - vertexValue G χ D) := by
  sorry

theorem deficit_ge_cut {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) (D : Finset E) :
    weight q D * (optimum G χ - vertexValue G χ D) ≤ optimum G χ - likelihood G χ q := by
  sorry

theorem symmetric_transition {r : ℕ} (hr : 2 ≤ r) (p : ℝ) (a b : Fin r) :
    (1 - (r : ℝ) * p) * (if a = b then 1 else 0) + ((r : ℝ) * p) / r =
      if a = b then 1 - ((r : ℝ) - 1) * p else p := by
  sorry

end LikelihoodFacesChallenge
