module

public import OneComponentNormal.Main

@[expose] public section

namespace OneComponentNormalChallenge

open OneComponentNormal OneComponentNormal.Core

open scoped BigOperators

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

theorem profileCount_recurrence (U : Finset ℕ) (M : Multiset ℕ) :
    profileCount U M = (if U.card = 1 ∧ M = 0 then 1 else 0) +
      ∑ x ∈ singleMarks M, profileCount U (M.erase x) +
      ∑ p ∈ leafSplits U ×ˢ markSplits M,
        profileCount p.1 p.2 * profileCount (U \ p.1) (M - p.2) := by
  exact OneComponentNormal.Core.profileCount_recurrence U M

theorem countDP_eq_profileCount (n : ℕ) (U : Finset ℕ) (M : Multiset ℕ)
    (h : 2 * U.card + M.card ≤ n) : countDP n U M = profileCount U M := by
  exact OneComponentNormal.Core.countDP_eq_profileCount n U M h

theorem exactCount_eq_count (U D : Finset ℕ) : exactCount U D = count U ∅ D := by
  exact OneComponentNormal.Core.exactCount_eq_count U D

theorem networkCountDP_correct (X : Finset ℕ) (k : ℕ) :
    networkCountDP X k = networkCount X k := by
  exact OneComponentNormal.Core.networkCountDP_correct X k

theorem count_eq_scalarCount (U S D : Finset ℕ) (hSD : Disjoint S D) :
    count U S D = scalarCount U.card S.card D.card := by
  exact OneComponentNormal.Core.count_eq_scalarCount U S D hSD

theorem networkCount_eq_choose_mul (X : Finset ℕ) (k : ℕ) :
    networkCount X k = X.card.choose k * scalarCount (X.card - k) 0 k := by
  exact OneComponentNormal.Core.networkCount_eq_choose_mul X k

theorem scalarCount_recurrence (o s d : ℕ) :
    scalarCount o s d = scalarStep scalarCount o s d := by
  exact OneComponentNormal.Core.scalarCount_recurrence o s d

theorem scalarDP_eq_scalarCount (fuel o s d : ℕ)
    (hfuel : 2 * o + s + 2 * d ≤ fuel) :
    scalarDP fuel o s d = scalarCount o s d := by
  exact OneComponentNormal.Core.scalarDP_eq_scalarCount fuel o s d hfuel

theorem scalarNetworkCount_correct (n k : ℕ) :
    scalarNetworkCount n k = networkCount (Finset.range n) k := by
  exact OneComponentNormal.Core.scalarNetworkCount_correct n k

end OneComponentNormalChallenge
