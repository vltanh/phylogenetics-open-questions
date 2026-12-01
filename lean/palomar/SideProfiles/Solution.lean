module
public import SideProfiles.Results
public section

namespace SideProfilesChallenge
open SideProfiles

theorem ambiguity_forces_type {n : ℕ} (hn : 2 ≤ n) (N : Network n) (h : ¬ identifiable N) :
    ∃ U t, theta N U t ∧ forbidden t :=
  SideProfiles.ambiguity_forces_type hn N h

theorem sharp_rule (S : Set Profile) :
    sufficient S ↔ ∀ t ∈ S, ¬ forbidden t :=
  SideProfiles.sharp_rule S

theorem single_blob_witness (t : Profile) (ht : forbidden t) :
    ∃ n, 2 ≤ n ∧ ∃ N : Network n, onlyTheta N t ∧ ¬ identifiable N :=
  SideProfiles.single_blob_witness t ht

theorem two_ports_suffice {n : ℕ} (hn : 2 ≤ n) (N : Network n)
    (h : ∀ U t, theta N U t → 2 ≤ t.2.1) : identifiable N :=
  SideProfiles.two_ports_suffice hn N h

theorem six_taxon_witness :
    ∃ N M : Network 6, onlyTheta N (1, 1, 1) ∧ ¬ isomorphic N M ∧
      (∀ i j, distance N i j = distance M i j) ∧
      ∀ i j, distance N i j = if i = j then 0 else if i.val / 2 = j.val / 2 then 3 else 8 :=
  SideProfiles.six_taxon_witness

end SideProfilesChallenge
