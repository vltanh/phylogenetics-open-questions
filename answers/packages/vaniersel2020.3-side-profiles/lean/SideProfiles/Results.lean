module

public import SideProfiles.Defs

public section

namespace SideProfiles

/-- Lemma 1 and the earlier suppressed-alt-path criterion. -/
theorem ambiguity_forces_type {n : ℕ} (hn : 2 ≤ n) (N : Network n) (h : ¬ identifiable N) :
    ∃ U t, theta N U t ∧ forbidden t := by
  sorry

/-- Theorem 2, an exact characterization of all allowed-profile rules. -/
theorem sharp_rule (S : Set Profile) :
    sufficient S ↔ ∀ t ∈ S, ¬ forbidden t := by
  sorry

/-- Theorem 2, sharp witnesses include exactly one theta in the input network. -/
theorem single_blob_witness (t : Profile) (ht : forbidden t) :
    ∃ n, 2 ≤ n ∧ ∃ N : Network n, onlyTheta N t ∧ ¬ identifiable N := by
  sorry

/-- Corollary 3, the sorted middle count enforces two doubly occupied sides. -/
theorem two_ports_suffice {n : ℕ} (hn : 2 ≤ n) (N : Network n)
    (h : ∀ U t, theta N U t → 2 ≤ t.2.1) : identifiable N := by
  sorry

/-- Corollary 3, the explicit six-taxon distance pattern. Its three occupied
sides give pendant form (1,1,0,0) for each choice of retained port. -/
theorem six_taxon_witness :
    ∃ N M : Network 6, onlyTheta N (1, 1, 1) ∧ ¬ isomorphic N M ∧
      (∀ i j, distance N i j = distance M i j) ∧
      ∀ i j, distance N i j = if i = j then 0 else if i.val / 2 = j.val / 2 then 3 else 8 := by
  sorry

end SideProfiles
