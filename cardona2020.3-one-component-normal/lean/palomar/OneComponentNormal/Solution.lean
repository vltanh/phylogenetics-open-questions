module

public import OneComponentNormal.Main

@[expose] public section

namespace OneComponentNormalChallenge

open OneComponentNormal OneComponentNormal.Core

theorem normal_iff_no_comparable_equal_marks (t : Core) :
    t.Normal ↔ ∀ r, ¬ Above t r r := by
  exact OneComponentNormal.Core.normal_iff_no_comparable_equal_marks t

theorem canonical_iso_iff_eq {t u : Core} (ht : t.Canonical) (hu : u.Canonical) :
    Iso t u ↔ t = u := by
  exact OneComponentNormal.Core.canonical_iso_iff_eq ht hu

theorem unique_canonical_representative {t : Core} (h : t.leaves.Nodup) :
    ∃! u : Core, u.Canonical ∧ Iso t u := by
  exact OneComponentNormal.Core.unique_canonical_representative h

theorem mem_objects_iff (U S D : Finset ℕ) (t : Core) :
    t ∈ objects U S D ↔ Matches U S D t := by
  exact OneComponentNormal.Core.mem_objects_iff U S D t

theorem exists_chain_of_one_leaf {t : Core} (h : t.leaves.card = 1) :
    ∃ rs a, t = chain rs a := by
  exact OneComponentNormal.Core.exists_chain_of_one_leaf h

theorem two_leaves_le_of_reticulation {U D : Finset ℕ} {t : Core}
    (hD : D.Nonempty) (h : Matches U ∅ D t) : 2 ≤ U.card := by
  exact OneComponentNormal.Core.two_leaves_le_of_reticulation hD h

theorem matches_two_leaves_unique (a b : ℕ) (hab : a < b) (D : Finset ℕ) (t : Core) :
    Matches {a, b} ∅ D t ↔
      ∃! p : List ℕ × List ℕ, (p.1 : Multiset ℕ) = D.val ∧
        (p.2 : Multiset ℕ) = D.val ∧ t = fork (chain p.1 a) (chain p.2 b) := by
  exact OneComponentNormal.Core.matches_two_leaves_unique a b hab D t

theorem count_two_leaves (U D : Finset ℕ) (hU : U.card = 2) :
    count U ∅ D = D.card.factorial ^ 2 := by
  exact OneComponentNormal.Core.count_two_leaves U D hU

theorem extremal_count_formula (X : Finset ℕ) :
    extremalCount X = X.card.choose 2 * (X.card - 2).factorial ^ 2 := by
  exact OneComponentNormal.Core.extremal_count_formula X

end OneComponentNormalChallenge
