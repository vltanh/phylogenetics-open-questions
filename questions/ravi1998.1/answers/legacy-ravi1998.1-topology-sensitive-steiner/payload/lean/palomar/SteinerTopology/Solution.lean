import SteinerTopology.Edge

/-! Full proof draft. This module does not import the Challenge.
Source-reviewed only: no compilation or kernel check has been run. -/

namespace SteinerTopologyChallenge

open SteinerTopology SteinerTopology.Tree

universe u v
variable {L : Type u} {X : Type v} [DecidableEq L] [PseudoMetricSpace X]
variable (ℓ : L → X) (M : Finset L → X)

/-- Lemma 2.1: representative support. -/
theorem sample_rep_mem (t : Tree L X) (z : Sample t)
    (hz : Law.Mem z (sample ℓ M t)) : z.1 ∈ leaves t := by
  exact SteinerTopology.Tree.sample_rep_mem ℓ M t z hz

/-- Lemma 2.1: distinct leaf occurrences. -/
theorem representative_injective {n : ℕ} {kids : Fin (n + 2) → Tree L X}
    (hdis : ∀ i j, i ≠ j → Disjoint (leaves (kids i)) (leaves (kids j)))
    (z : (i : Fin (n + 2)) → Sample (kids i))
    (hz : ∀ i, (z i).1 ∈ leaves (kids i)) : Function.Injective (fun i => (z i).1) := by
  exact SteinerTopology.Tree.representative_injective hdis z hz

/-- Lemma 2.1: literal candidate labels. -/
theorem sample_admissible (p : ℕ) (t : Tree L X) (hu : Unique t)
    (hp : DegreeBound p t) (z : Sample t) (hz : Law.Mem z (sample ℓ M t)) :
    Admissible (Candidate (leaves t) p ℓ M) ℓ t z.2 := by
  exact SteinerTopology.Tree.sample_admissible ℓ M p t hu hp z hz

/-- Lemma 2.2: boundary-potential induction. -/
theorem sample_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (sample ℓ M t).expect (objective ℓ t a b) ≤ bound ℓ t a b := by
  exact SteinerTopology.Tree.sample_bound ℓ M p hM t hu hp a b ha hb

/-- Theorem 1.1: actual candidate witness. -/
theorem exists_candidate_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) :
    ∃ A : Labeling t, Admissible (Candidate (leaves t) p ℓ M) ℓ t A ∧
      cost ℓ t A ≤ bound ℓ t 0 0 := by
  exact SteinerTopology.Tree.exists_candidate_bound ℓ M p hM t hu hp

/-- Theorem 1.1: weighted candidate optimum. -/
theorem algorithm_bound (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) :
    algorithmCost p ℓ M t ≤ bound ℓ t 0 0 := by
  exact SteinerTopology.Tree.algorithm_bound ℓ M p hM t hu hp

/-- Theorem 1.1: coefficient certificate. -/
theorem algorithm_ratio (p : ℕ) (hM : MedianSpec p ℓ M) (t : Tree L X)
    (hu : Unique t) (hp : DegreeBound p t) (R : ℝ)
    (hcap : CoefficientCap t 0 0 R) :
    algorithmCost p ℓ M t ≤ R * referenceCost ℓ t := by
  exact SteinerTopology.Tree.algorithm_ratio ℓ M p hM t hu hp R hcap

/-- Corollary 3.1: nonregular degree range, root exempt. -/
theorem root_degree_range_ratio (p d : ℕ) (hd : 2 ≤ d) (hM : MedianSpec p ℓ M)
    (t : Tree L X) (hu : Unique t) (hp : DegreeBound p t)
    (hmin : RootMinimumDegree d t) :
    algorithmCost p ℓ M t ≤ ((d + 1 : ℝ) / (d - 1)) * referenceCost ℓ t := by
  exact SteinerTopology.Tree.root_degree_range_ratio ℓ M p d hd hM t hu hp hmin

/-- Corollary 3.2: finite-depth envelope. -/
theorem path_coefficient_envelope (d : ℕ) (hd : 2 ≤ d) (ds : List ℕ)
    (hds : ∀ k ∈ ds, d ≤ k) :
    pathCoefficient ds ≤
      ((d + 1 : ℝ) - 2 / (d : ℝ) ^ ds.length) / (d - 1) := by
  exact SteinerTopology.path_coefficient_envelope d hd ds hds

/-- Corollary 3.2: equality for a constant degree path. -/
theorem pathCoefficient_replicate (d h : ℕ) (hd : 2 ≤ d) :
    pathCoefficient (List.replicate h d) =
      ((d + 1 : ℝ) - 2 / (d : ℝ) ^ h) / (d - 1) := by
  exact SteinerTopology.pathCoefficient_replicate d h hd

/-- Theorem 3.3: original-edge witness. -/
theorem edge_candidate_bound (p : ℕ) (hp : 2 ≤ p) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (hpl : DegreeBound p left) (hpr : DegreeBound p right) :
    ∃ A : Labeling left, ∃ B : Labeling right,
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ left A ∧
      Admissible (Candidate (leaves left ∪ leaves right) p ℓ M) ℓ right B ∧
      edgeCost ℓ left right A B ≤
        dist (rootReference ℓ left) (rootReference ℓ right) +
          bound ℓ left 1 1 + bound ℓ right 1 1 := by
  exact SteinerTopology.Tree.edge_candidate_bound ℓ M p hp hM left right hl hr hdis hpl hpr

/-- Theorem 3.3: original-edge ratio. -/
theorem edge_algorithm_ratio (p : ℕ) (hp : 2 ≤ p) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (hpl : DegreeBound p left) (hpr : DegreeBound p right)
    (R : ℝ) (hR : 1 ≤ R)
    (hcl : CoefficientCap left 1 1 R) (hcr : CoefficientCap right 1 1 R) :
    edgeAlgorithmCost p ℓ M left right ≤
      R * (referenceCost ℓ left + referenceCost ℓ right +
        dist (rootReference ℓ left) (rootReference ℓ right)) := by
  exact SteinerTopology.Tree.edge_algorithm_ratio ℓ M p hp hM left right hl hr hdis hpl hpr R hR hcl hcr

end SteinerTopologyChallenge
