module

public import TreeThresholds.DiagramDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Relation

variable {X : Type*} [DecidableEq X]

abbrev Family (X : Type*) := ∀ n, Diagram X (Fin n) → Prop

structure Shape (U : Finset (Label X)) (μ : Profile X) : Prop where
  includes : ∀ x, single x ∈ U
  ends : ∀ p ∈ U, p.val ⊆ μ p
  fixed : ∀ x, μ (single x) = {x}
  close : ∀ q ∈ U, ∀ p ∈ U, p.val ⊆ μ q → μ p ⊆ μ q

def Allows (N : Family X) (U : Finset (Label X)) (μ : Profile X) (n : ℕ) : Prop :=
  ∃ C l G, N n G ∧ G.LocalOn (· ∈ U) μ C l

def fullInput (U : Finset (Label X)) (μ : Profile X) : Input X where
  raw := (U ×ˢ U).filter (fun a => μ a.1 ⊆ μ a.2)
  incomparable := (U ×ˢ U).filter (fun a => ¬ μ a.1 ⊆ μ a.2 ∧ ¬ μ a.2 ⊆ μ a.1)
  comparable := ∅

variable [Fintype X]

noncomputable def domain (i : Input X) : Finset (Label X) := by
  classical
  exact univ.filter (Support i)

noncomputable def spectrum (N : Family X) (U : Finset (Label X)) :
    Finset (Profile X) := by
  classical
  exact univ.filter fun μ => Shape U μ ∧ ∃ n, Allows N U μ n

end TreeThresholdsDraft
