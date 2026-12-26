import StochasticConsensus.Rigidity

namespace StochasticConsensus
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem meet_pareto {F : Type*} (K : Kernel S) (feature : S → Set F)
    (hP : KernelPareto K feature) (x y : S) :
    feature x ∩ feature y ⊆ feature (meet K x y) := by
  apply hP x y (meet K x y)
  rw [prob_eq_point]
  simp [point]

theorem meet_neutral {G : Type*} (K : Kernel S) (act : G → Equiv S S)
    (hN : KernelNeutral K act) (g : G) (x y : S) :
    meet K (act g x) (act g y) = act g (meet K x y) := by
  have h := hN g x y (meet K x y)
  rw [prob_eq_point, prob_eq_point] at h
  by_contra hn
  simp [point, Ne.symm hn] at h

/-- An explicit transfer of a deterministic impossibility theorem. The
    `no_deterministic` hypothesis is external in the phylogenetic application:
    DHP Lemma 2.9. It is a literal hypothesis, not a new axiom. The general
    stochastic rigidity theorem requires no deterministic obstruction. -/
theorem stochastic_obstruction_transfer
    {G F : Type*} (act : G → Equiv S S) (feature : S → Set F)
    (no_deterministic : ∀ m : S → S → S,
      (∀ x y, m x y = m y x) →
      (∀ x, m x x = x) →
      (∀ x y z, m (m x y) z = m x (m y z)) →
      (∀ g x y, m (act g x) (act g y) = act g (m x y)) →
      (∀ x y, feature x ∩ feature y ⊆ feature (m x y)) → False)
    (K : Kernel S) (hN : KernelNeutral K act) (hP : KernelPareto K feature) :
    False :=
  no_deterministic (meet K) (meet_comm K) (meet_idem K) (meet_assoc K)
    (meet_neutral K act hN) (meet_pareto K feature hP)

end
end StochasticConsensus
