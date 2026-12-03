import PhyloSampling.Definitions

open scoped BigOperators

namespace PhyloSampling

/-- A state component either contains the root or has one incoming state change. -/
theorem components_from_entries {n k r : ℕ} (profile : Profile n k r)
    (root : Fin n) (parent : ParentMap n) (hp : rootConnected root parent)
    (j : Fin k) (s : Fin r) (chosen : Finset (Fin n))
    (hchosen : componentRepresentatives profile parent j s chosen) :
    chosen.card = (if profile root j = s then 1 else 0) + incomingCount profile parent j s := by
  sorry

/-- The determinant enumerates the rooted trees with component-entry monomials. -/
theorem polynomial_laplacian {n k r : ℕ} (profile : Profile n k r)
    (allowed : Admission n) (root : Fin n) :
    (reducedLap profile allowed root).det =
      ∑ parent ∈ histories root allowed,
        ∏ v ∈ Finset.univ.erase root, polyArc profile allowed (parent v) v := by
  sorry

/-- Fixing the next parent partitions every cap or exact-profile subensemble. -/
theorem parent_partition {n : ℕ} (allowed : Admission n) (root v : Fin n) (h : v ≠ root)
    (valid : ParentMap n → Prop) [DecidablePred valid] :
    ((histories root allowed).filter valid).card =
      ∑ u, ((histories root (fixParent allowed v u)).filter valid).card := by
  sorry

/-- In the one-character case, the internal-edge histogram polynomial factors by state. -/
theorem cayley_histogram {n r : ℕ} (color : Fin n → Fin r)
    (root : Fin n) (hr : 2 ≤ r) (used : ∀ s, 0 < colorSize color s) :
    (∑ parent ∈ histories root (fun _ _ => true),
      ∏ v ∈ Finset.univ.erase root, sameColorWeight color (parent v) v) =
      (MvPolynomial.C (n : ℤ)) ^ (r - 2) *
      ∏ s, (MvPolynomial.C ((n : ℤ) - (colorSize color s : ℤ)) +
        MvPolynomial.C (colorSize color s : ℤ) * MvPolynomial.X s) ^ (colorSize color s - 1) := by
  sorry

end PhyloSampling
