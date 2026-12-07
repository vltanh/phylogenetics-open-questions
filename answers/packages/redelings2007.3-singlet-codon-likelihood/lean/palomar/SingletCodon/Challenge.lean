module

public import SingletCodon.Defs

public section

open scoped BigOperators

namespace SingletCodon

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem codon_generator_balance {L : Type*} [DecidableEq L]
    (pi : Triplet A → ℝ) (exchange : Triplet A → Triplet A → ℝ)
    (label : Triplet A → L) (omega : ℝ)
    (hsym : ∀ x y, exchange x y = exchange y x) (x y : Triplet A) :
    pi x * generator pi exchange label omega x y =
      pi y * generator pi exchange label omega y x := by
  sorry

omit [DecidableEq A] in
theorem condition_on_supported_triplets {n : ℕ} {P O : Type*}
    [Fintype P] [DecidableEq P] [Fintype O] [DecidableEq O] (s : Pattern n P) (pi : Triplet A → ℝ)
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

omit [DecidableEq A] in
theorem no_transmission (k : Triplet A → Triplet A → ℝ)
    (hk : Stochastic k) (x y : Triplet A) :
    transmission k x y ∅ = 1 := by
  sorry

theorem frontier_step_exact {H E R C : Type*} [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E]
    [Fintype C] (F : (H → C) → (E → C) → R → ℝ) (G : (E → C) → R → ℝ)
    (r : R) :
    (∑ e : E → C, (∑ p : H → C, F p e r) * G e r) =
    ∑ q : (H ⊕ E) → C, F (q ∘ Sum.inl) (q ∘ Sum.inr) r * G (q ∘ Sum.inr) r := by
  sorry

theorem active_variables_le {W V E : Type*} [Fintype V] [Fintype E]
    (active : Finset W) (rowOrEdge : {v // v ∈ active} → V ⊕ E)
    (h : Function.Injective rowOrEdge) :
    active.card ≤ Fintype.card V + Fintype.card E := by
  sorry

theorem triangular_mass {n : ℕ} (X : Fin n → Type*) [∀ i, Fintype (X i)]
    (reference : (i : Fin n) → X i)
    (factor : (i : Fin n) → ((i : Fin n) → X i) → X i → ℝ)
    (past : ∀ i a b, (∀ j, j < i → a j = b j) → ∀ v, factor i a v = factor i b v)
    (rows : ∀ i a, ∑ v, factor i a v = 1) :
    (∑ a : (i : Fin n) → X i, ∏ i, factor i a (a i)) = 1 := by
  sorry

omit [DecidableEq A] in
theorem joint_is_normalized {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (s : Pattern n P) (pi : Triplet A → ℝ)
    (k : P → Triplet A → Triplet A → ℝ) (h : Fin n → Fin 3 → A → ℝ)
    (hpi : Probability pi) (hk : ∀ p, Stochastic (k p))
    (hh : ∀ t i, Probability (h t i)) :
    Probability (fun u : (Fin n → Triplet A) × (P → Triplet A) =>
      jointWeight s pi k h u.1 u.2) := by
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

end SingletCodon
