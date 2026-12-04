module

public import ThresholdSchedules.Main

@[expose] public section

namespace ThresholdSchedulesChallenge

open ThresholdSchedules

variable {α : Type*} [DecidableEq α]

/-- Theorem 1, exact local safety in the representative quartet window. -/
theorem exact_threshold {V : Type*} [Fintype α] [Fintype V] [LinearOrder α]
    (T : Phylogeny α V) (hcard : 4 ≤ Fintype.card α) (q : ℝ) :
    (∀ F : Phylogeny α V,
        (∀ K, MaxClique T.leafDistance q Finset.univ K → T.Agrees F K) →
        T.Agrees F Finset.univ) ↔
      ∀ K, T.Representative K → Clique T.leafDistance q K := by
  exact ThresholdSchedulesProof.exact_threshold T hcard q

/-- Lemma 2, a diameter pair describes a ball-intersection trace. -/
theorem diameter_trace [MetricSpace α] (hmid : MidpointLaw α)
    (U S : Finset α) (centers : Set (α × ℝ))
    (hS : ∀ x, x ∈ S ↔ x ∈ U ∧ ∀ p ∈ centers, dist p.1 x ≤ p.2)
    {a b : α} (hab : Diametral dist S a b) :
    S = DiameterTrace U a b := by
  exact ThresholdSchedulesProof.diameter_trace hmid U S centers hS hab

/-- Lemma 2, every maximal threshold clique is a relative diameter-ball trace. -/
theorem clique_trace [MetricSpace α] (hmid : MidpointLaw α)
    {S K : Finset α} {q : ℝ} (hK : MaxClique dist q S K) :
    ∃ a b, Diametral dist K a b ∧ K = DiameterTrace S a b := by
  exact ThresholdSchedulesProof.clique_trace hmid hK

/-- Theorem 3, a quadratic bound on all recursive disk states. -/
theorem reachable_bound [MetricSpace α] (hmid : MidpointLaw α)
    (U : Finset α) (hU : U.Nonempty) :
    (StateSets U).card ≤ U.card.choose 2 + U.card := by
  exact ThresholdSchedulesProof.reachable_bound hmid U hU

/-- Theorem 3, a split attains the height bound if every child attains
    the bound reduced by one. -/
theorem height_recurrence (R : DiskRule α) (cap h : ℕ) (S : Finset α)
    (hS : cap < S.card) :
    Schedule R cap (h + 1) S ↔
      ∃ kids, R.legal S kids ∧ ∀ C ∈ kids, Schedule R cap h C := by
  exact ThresholdSchedulesProof.height_recurrence R cap h S hS

/-- Proposition 4, the final arithmetic of the forced-recursion family. -/
theorem ratios_approach_one (c gap : ℝ) (hc : c < 1) (hgap : 0 ≤ gap) :
    ∃ M : ℕ, 0 < M ∧
      ∀ p q : ℝ, 0 ≤ p → p ≤ 2 * (M : ℝ) + gap → 2 * (M : ℝ) ≤ q → c * p < q := by
  exact ThresholdSchedulesProof.ratios_approach_one c gap hc hgap

/-- Proposition 5, the exact DCM2 cardinalities on the nine groups. -/
theorem size_reentry :
    HasSeparatorAtMost 76 14 ∧ ¬ HasSeparatorAtMost 76 13 ∧
    HasSeparatorAtMost 77 15 ∧ ¬ HasSeparatorAtMost 77 14 ∧
    HasSeparatorAtMost 85 14 ∧ ¬ HasSeparatorAtMost 85 13 := by
  exact ThresholdSchedulesProof.size_reentry

/-- Proposition 6, exact signed circular inversion distances for integral
    weighted binary phylogenies. -/
theorem integral_embedding {V : Type*} [Fintype α] [Fintype V]
    (T : Phylogeny α V) (hInt : ∀ a b, T.graph.Adj a b →
      ∃ k : ℕ, T.length a b = (k : ℝ)) :
    ∃ m : ℕ, ∃ genome : α → List ℤ, (∀ a, UsesMarkers m (genome a)) ∧
      ∀ a b, ∃ d : ℕ, T.leafDistance a b = (d : ℝ) ∧
        ExactSteps d (genome a) (genome b) ∧
        ∀ j < d, ¬ ExactSteps j (genome a) (genome b) := by
  exact ThresholdSchedulesProof.integral_embedding T hInt

end ThresholdSchedulesChallenge
