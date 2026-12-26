module
public import FixedTaxonLikelihood.Defs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihood

def Arc {d : ℕ} (S : Set (Parameters d)) (x y : Parameters d) : Prop :=
  ∃ γ : ℝ → Parameters d, γ 0 = x ∧ γ 1 = y ∧
    ContinuousOn γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc 0 1, γ t ∈ S) ∧
    ∀ t ∈ Set.Ioo 0 1, ∀ i, DifferentiableAt ℝ (fun u => γ u i) t

def Sampled {d m : ℕ} (p : Factors d m) (c : Counts m)
    (samples : (Fin d → Coord) → Finset (Parameters d)) : Prop :=
  (∀ tag z, z ∈ samples tag → z ∈ stationary p c tag) ∧
    ∀ tag x, x ∈ stationary p c tag →
      ∃ z ∈ samples tag, Relation.ReflTransGen (Arc (stationary p c tag)) x z

def interiorCube (d : ℕ) : Set (Parameters d) := {x | ∀ i, x i ∈ Set.Ioo 0 1}

end FixedTaxonLikelihood
