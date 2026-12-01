import SteinerTopology.Main

namespace SteinerTopology.Tree

universe u v
variable {L : Type u} {X : Type v} [DecidableEq L] [PseudoMetricSpace X]
variable (ℓ : L → X) (M : Finset L → X)

@[simp] theorem edgeJoin_leaves (left right : Tree L X) :
    leaves (edgeJoin ℓ left right) = leaves left ∪ leaves right := by
  simp [edgeJoin, leaves, twoChildren, Finset.univ_fin2]

theorem edgeJoin_unique (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right)) : Unique (edgeJoin ℓ left right) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [twoChildren] using hl
    · simpa [twoChildren] using hr
  · intro i j hne
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · simpa [twoChildren] using hdis
    · simpa [twoChildren] using hdis.symm
    · exact False.elim (hne rfl)

theorem edgeJoin_degree (p : ℕ) (hp : 2 ≤ p) (left right : Tree L X)
    (hl : DegreeBound p left) (hr : DegreeBound p right) :
    DegreeBound p (edgeJoin ℓ left right) := by
  refine ⟨hp, ?_⟩
  intro i
  fin_cases i
  · simpa [twoChildren] using hl
  · simpa [twoChildren] using hr

/-- The original edge is retained; only the auxiliary root is discarded. -/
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
  rcases exists_candidate_bound ℓ M p hM (edgeJoin ℓ left right)
      (edgeJoin_unique ℓ left right hl hr hdis)
      (edgeJoin_degree ℓ p hp left right hpl hpr) with ⟨A, hA, hcost⟩
  have hleft : Admissible (Candidate (leaves left ∪ leaves right) p ℓ M)
      ℓ left (A.2 0) := by
    simpa only [edgeJoin_leaves, twoChildren, if_pos rfl] using hA.2 0
  have hright : Admissible (Candidate (leaves left ∪ leaves right) p ℓ M)
      ℓ right (A.2 1) := by
    simpa [twoChildren] using hA.2 1
  refine ⟨A.2 0, A.2 1, hleft, hright, ?_⟩
  have hcollapse := collapse_root_edge ℓ left right (A.2 0) (A.2 1) A.1
  simp only [edgeJoin, cost, bound, Fin.sum_univ_two, twoChildren] at hcost
  simp at hcost
  dsimp [edgeCost]
  linarith

/-- The exact source candidate objective on the original, unsplit edge. -/
theorem edge_algorithm_bound (p : ℕ) (hp : 2 ≤ p) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (hpl : DegreeBound p left) (hpr : DegreeBound p right) :
    edgeAlgorithmCost p ℓ M left right ≤
      dist (rootReference ℓ left) (rootReference ℓ right) +
        bound ℓ left 1 1 + bound ℓ right 1 1 := by
  rcases edge_candidate_bound ℓ M p hp hM left right hl hr hdis hpl hpr with
    ⟨A, B, hA, hB, hcost⟩
  have hle : edgeAlgorithmCost p ℓ M left right ≤ edgeCost ℓ left right A B := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨U, V, _, _, rfl⟩
      exact add_nonneg (add_nonneg (cost_nonneg ℓ left U) (cost_nonneg ℓ right V)) dist_nonneg
    · exact ⟨A, B, hA, hB, rfl⟩
  exact hle.trans hcost

/-- Full coefficient-ratio theorem for an arbitrary selected edge of a tree. -/
theorem edge_algorithm_ratio (p : ℕ) (hp : 2 ≤ p) (hM : MedianSpec p ℓ M)
    (left right : Tree L X) (hl : Unique left) (hr : Unique right)
    (hdis : Disjoint (leaves left) (leaves right))
    (hpl : DegreeBound p left) (hpr : DegreeBound p right)
    (R : ℝ) (hR : 1 ≤ R)
    (hcl : CoefficientCap left 1 1 R) (hcr : CoefficientCap right 1 1 R) :
    edgeAlgorithmCost p ℓ M left right ≤
      R * (referenceCost ℓ left + referenceCost ℓ right +
        dist (rootReference ℓ left) (rootReference ℓ right)) := by
  have hbase := edge_algorithm_bound ℓ M p hp hM left right hl hr hdis hpl hpr
  have hleft := bound_le_cap ℓ left 1 1 R hcl
  have hright := bound_le_cap ℓ right 1 1 R hcr
  have hedge := mul_le_mul_of_nonneg_right hR
    (show 0 ≤ dist (rootReference ℓ left) (rootReference ℓ right) from dist_nonneg)
  simp only [one_mul] at hedge
  nlinarith

end SteinerTopology.Tree
