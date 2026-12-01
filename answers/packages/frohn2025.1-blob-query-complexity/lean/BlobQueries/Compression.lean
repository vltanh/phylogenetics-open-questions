module

public import BlobQueries.Defs

@[expose] public section

namespace BlobQueries

/-- A persistent cut separating the new leaf and `target` from the other
two representatives forces the first split. Cyclic covariance then gives
exactly the response contract required by the branch tournament. -/
theorem responsive_of_cut {α : Type} (query : α → α → α → Answer) (target : α)
    (hcyclic : ∀ a b c, query b c a = rotate (query a b c))
    (hcut : ∀ b c, target ≠ b → target ≠ c → b ≠ c → query target b c = .first) :
    Responsive query target := by
  intro a b c hab hac hbc ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | ht | ht
  · subst a
    simp [hcut b c hab hac hbc, picked]
  · subst b
    have hfirst := hcut c a hbc hab.symm hac.symm
    have hrot := hcyclic a target c
    rw [hfirst] at hrot
    cases hq : query a target c <;> simp [hq, rotate, picked] at hrot ⊢
  · subst c
    have hfirst := hcut a b hac.symm hbc.symm hab
    have hrot := hcyclic target a b
    rw [hfirst] at hrot
    simp [hrot, rotate, picked]

/-- Exact compression of a universal fixed-side split test.

The hypotheses state the two consequences of a persistent pendant cut:
tests with two taxa in the anchor's component are automatic, and replacing
a taxon in any other component by its representative preserves the answer.
The representative of each taxon remains on the tested side.
-/
theorem compressed_test_iff {α : Type} (Q : α → Prop) (A : α → Prop)
    (rep : α → α) (anchor : α)
    (hside : ∀ z, A z → A (rep z))
    (hautomatic : ∀ z, A z → z ≠ anchor → rep z = anchor → Q z)
    (hsubstitute : ∀ z, A z → rep z ≠ anchor → (Q z ↔ Q (rep z))) :
    (∀ z, A z → z ≠ anchor → Q z) ↔
      (∀ z, A z → rep z ≠ anchor → Q (rep z)) := by
  constructor
  · intro h z hz hr
    exact h (rep z) (hside z hz) hr
  · intro h z hz hne
    by_cases hr : rep z = anchor
    · exact hautomatic z hz hne hr
    · exact (hsubstitute z hz hr).mpr (h z hz hr)

/-- A continuing compressed centroid search has at least four active
leaves. The retained side contains at most half of them, and one boundary
representative is added. This is a three-quarter contraction. -/
theorem compressed_size_contraction (old next : Nat)
    (hlarge : 4 ≤ old) (hhalf : 2 * next ≤ old + 2) :
    4 * next ≤ 3 * old := by omega

end BlobQueries
