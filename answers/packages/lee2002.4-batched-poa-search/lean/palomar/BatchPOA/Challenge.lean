import BatchPOA.Defs

noncomputable section

namespace BatchPOAChallenge

open BatchPOA

variable {d n m k r : ℕ}

/-- Section 2. Ordered interning constructs a topological quotient with distinct signatures. -/
theorem intern_gives_projection (g : Graph d n) (hg : Topological g) :
    let built := build g
    let q := quotient built.1
    Topological q ∧ DistinctSignatures q ∧
      ∃ p : Projection g q, ∀ v, (p.vertex v).val = built.2 v := by
  sorry

/-- Theorem 1. Any quotient path lifts to the fixed original endpoint. -/
theorem path_lifts (g : Graph d n) (q : Graph d m) (p : Projection g q)
    (path : List (Fin m)) (v : Fin n) (hp : EndsAt q path (p.vertex v)) :
    ∃ lifted : List (Fin n), EndsAt g lifted v ∧ lifted.map p.vertex = path := by
  sorry

/-- Theorem 1. Projection preserves the complete endpoint score set. -/
theorem endpoint_scores_eq (g : Graph d n) (q : Graph d m) (p : Projection g q)
    (costs : Gaps) (x : List (Fin d)) (v : Fin n) (last : Mode) :
    endpointScores g costs x v last = endpointScores q costs x (p.vertex v) last := by
  sorry

/-- Theorem 1. Every other stable partition refines this one. -/
theorem stable_partition_refines (g : Graph d n) (q : Graph d m) (q' : Graph d k)
    (hg : Topological g) (p : Projection g q) (p' : Projection g q')
    (distinct : DistinctSignatures q) (u v : Fin n) (same : p'.vertex u = p'.vertex v) :
    p.vertex u = p.vertex v := by
  sorry

/-- Theorem 2. Grouping identical lists preserves the family score. -/
theorem posted_max_eq (members : Fin r → Finset (Fin m)) (score : Fin m → ℤ)
    (family : Fin r) :
    reported members score family = maxOn (members family) score := by
  sorry

/-- Section 3. Reversing a graph and query preserves attainable local affine scores. -/
theorem reverse_affine_scores (g : Graph d n) (costs : Gaps) (x : List (Fin d)) :
    scoresFor g costs x = scoresFor (BatchPOA.reverse g) costs x.reverse := by
  sorry

/-- Theorem 3. Full query-length score witnesses a perfect path spelling. -/
theorem full_match_iff_spells (pred : Fin n → Finset (Fin n)) (label : Fin n → Fin 2)
    (word : List (Fin 2)) :
    (word.length : ℤ) ∈ scoresFor (binaryGraph pred label) unitCosts word ↔
      spells (binaryGraph pred label) label word := by
  sorry

/-- Theorem 3. Equality of every optimum is equivalent to binary path-language equality. -/
theorem binary_score_equivalence (pg : Fin n → Finset (Fin n))
    (ph : Fin m → Finset (Fin m)) (lg : Fin n → Fin 2) (lh : Fin m → Fin 2)
    (hg : Topological (binaryGraph pg lg)) (hh : Topological (binaryGraph ph lh)) :
    (∀ x z,
      IsGreatest (scoresFor (binaryGraph pg lg) unitCosts x) z ↔
        IsGreatest (scoresFor (binaryGraph ph lh) unitCosts x) z) ↔
      ∀ word, spells (binaryGraph pg lg) lg word ↔ spells (binaryGraph ph lh) lh word := by
  sorry

end BatchPOAChallenge
