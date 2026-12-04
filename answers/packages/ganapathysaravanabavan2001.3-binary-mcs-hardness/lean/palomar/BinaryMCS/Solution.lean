import BinaryMCS.Defs

open BinaryMCS
open scoped BigOperators

namespace BinaryMCSChallenge

variable {L : Type*} [DecidableEq L]

/-- The crossing-cluster witnesses used by the local triple and quartet tests. -/
theorem crossing_clusters_forbid_compatibility
    (first second : Finset (Finset L)) (X A B : Finset L) (x y z : L)
    (hA : A ∈ first) (hB : B ∈ second)
    (hXx : x ∈ X) (hXy : y ∈ X) (hXz : z ∈ X)
    (hxx : x ∈ A ∩ B) (hyA : y ∈ A) (hyB : y ∉ B) (hzA : z ∉ A) (hzB : z ∈ B) :
    ¬ rootedCompatible first second X := by
  sorry

theorem cover_witness_score (setCount q : ℕ) (hcount : q ≤ setCount) :
    (setCount - q) * privateSize q + q * (3 * payloadSize q) =
      threshold setCount q := by
  sorry

theorem too_few_full_gadgets (setCount q : ℕ) (hq : 0 < q)
    (retained : Fin setCount → ℕ) (full : Finset (Fin setCount))
    (hfull : full.card ≤ q - 1)
    (hbound : ∀ i, retained i ≤
      privateSize q + (if i ∈ full then payloadSize q - 1 else 0)) :
    (∑ i : Fin setCount, retained i) < threshold setCount q := by
  sorry

theorem rooting_at_retained_leaf (first second : Finset (Finset L))
    (X : Finset L) (a : L) (ha : a ∉ X)
    (hfirst : ∀ A ∈ first, a ∉ A) (hsecond : ∀ B ∈ second, a ∉ B) :
    splitCompatible first second (insert a X) ↔ rootedCompatible first second X := by
  sorry

/-- The optimum identity from the two directions of the anchor construction. -/
theorem retained_anchor_optimum (original anchors : Finset L)
    (rooted unrooted : Finset L → Prop)
    (hdisjoint : Disjoint original anchors) (hsize : original.card < anchors.card)
    (hadd : ∀ X ⊆ original, rooted X → unrooted (X ∪ anchors))
    (horient : ∀ Y ⊆ original ∪ anchors, unrooted Y →
      (Y ∩ anchors).Nonempty → rooted (Y ∩ original))
    (X : Finset L) (hX : X ⊆ original) (hroot : rooted X)
    (hmax : ∀ Z ⊆ original, rooted Z → Z.card ≤ X.card) :
    unrooted (X ∪ anchors) ∧
      ∀ Y ⊆ original ∪ anchors, unrooted Y → Y.card ≤ X.card + anchors.card := by
  sorry

end BinaryMCSChallenge
