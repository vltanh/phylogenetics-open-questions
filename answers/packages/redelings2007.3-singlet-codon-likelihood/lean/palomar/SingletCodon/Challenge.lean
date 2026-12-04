import SingletCodon

open scoped BigOperators
open SingletCodon

namespace SingletCodonChallenge

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem codon_generator_balance {L : Type*} [DecidableEq L]
    (pi : Triplet A → ℝ) (exchange : Triplet A → Triplet A → ℝ)
    (label : Triplet A → L) (omega : ℝ)
    (hsym : ∀ x y, exchange x y = exchange y x) (x y : Triplet A) :
    pi x * generator pi exchange label omega x y =
      pi y * generator pi exchange label omega y x := by
  sorry

theorem joint_is_normalized {n : ℕ} {P : Type*} [Fintype P]
    (s : Pattern n P) (pi : Triplet A → ℝ)
    (k : P → Triplet A → Triplet A → ℝ) (h : Fin n → Fin 3 → A → ℝ)
    (hpi : Probability pi) (hk : ∀ p, Stochastic (k p))
    (hh : ∀ t i, Probability (h t i)) :
    Probability (fun u : (Fin n → Triplet A) × (P → Triplet A) =>
      jointWeight s pi k h u.1 u.2) := by
  sorry

theorem condition_on_supported_triplets {n : ℕ} {P O : Type*}
    [Fintype P] [Fintype O] (s : Pattern n P) (pi : Triplet A → ℝ)
    (k : P → Triplet A → Triplet A → ℝ) (h : Fin n → Fin 3 → A → ℝ)
    (keep : (Fin n → Triplet A) → Prop) (read : O → Fin n × Fin 3)
    (hpi : Probability pi) (hk : ∀ p, Stochastic (k p))
    (hh : ∀ t i, Probability (h t i))
    (hpositive : 0 < supportMass s pi k h keep) :
    Probability (fun y => observedMass s pi k h keep read y /
      supportMass s pi k h keep) := by
  sorry

theorem gap_free_transmission (k : Triplet A → Triplet A → ℝ)
    (x y : Triplet A) :
    transmission k x y Finset.univ = k x y := by
  sorry

theorem no_transmission (k : Triplet A → Triplet A → ℝ)
    (hk : Stochastic k) (x y : Triplet A) :
    transmission k x y ∅ = 1 := by
  sorry

/-- Scan step with earlier variables H, variables E closing at this column,
and values r for the retained variables. G depends only on the current column. -/
theorem frontier_step_exact {H E R C : Type*} [Fintype H] [Fintype E]
    [Fintype C] (F : (H → C) → (E → C) → R → ℝ) (G : (E → C) → R → ℝ)
    (r : R) :
    (∑ e : E → C, (∑ p : H → C, F p e r) * G e r) =
    ∑ q : (H ⊕ E) → C, F (q ∘ Sum.inl) (q ∘ Sum.inr) r * G (q ∘ Sum.inr) r := by
  sorry

/-- Active intervals inject into their rows or proposal edges at each column. -/
theorem active_variables_le {W V E : Type*} [Fintype V] [Fintype E]
    (active : Finset W) (rowOrEdge : {v // v ∈ active} → V ⊕ E)
    (h : Function.Injective rowOrEdge) :
    active.card ≤ Fintype.card V + Fintype.card E := by
  sorry

theorem split_triplet_probability :
    (∑ x : Triplet (Fin 2), binaryLaw x * indicator (x 0 = 0 ∧ x 2 = 0)) = 2 / 5 ∧
    (∑ x : Triplet (Fin 2), binaryLaw x * indicator (x 0 = 0)) = 1 / 2 ∧
    (∑ x : Triplet (Fin 2), binaryLaw x * indicator (x 2 = 0)) = 1 / 2 := by
  sorry

theorem root_orientation_example :
    binaryLaw (fun _ => 0) = 1 / 5 ∧
    ((∑ x : Triplet (Fin 2), binaryLaw x * indicator (x 0 = 0 ∧ x 1 = 0))
      * (1 / 2 : ℝ)) = 1 / 8 := by
  sorry

theorem normalized_root_mixture {Root Outcome : Type*}
    [Fintype Root] [Fintype Outcome] (prior : Root → ℝ)
    (law : Root → Outcome → ℝ) (hprior : Probability prior)
    (hlaw : ∀ r, Probability (law r)) :
    Probability (fun y => ∑ r, prior r * law r y) := by
  sorry

end

end SingletCodonChallenge
