import QuartetRepair.Defs

set_option autoImplicit false

namespace QuartetRepairChallenge

open QuartetRepair

/-- Lemma 1. A missing split has a lost quartet whose central path is just its edge. -/
theorem split_has_private_quartet {V W X : Type} [Finite V] [Finite W]
    (T : Phylo V X) (S : Phylo W X) (hT : T.Valid) (hS : S.Valid)
    (u v : V) (he : internal T u v) (hmiss : ¬splitDisplayed S (edgeSide T u v)) :
    ∃ q : Quartet X, privateAt T u v q ∧ displays T q ∧ ¬displays S q := by
  sorry

/-- The central edge is identified by the quartet support, up to orientation. -/
theorem private_edge_unique {V X : Type} [Finite V] [DecidableEq X]
    (T : Phylo V X) (hT : T.Valid) (u v x y : V) (q r : Quartet X)
    (hq : privateAt T u v q) (hr : privateAt T x y r)
    (heq : Quartet.support q = Quartet.support r) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  sorry

/-- Lemma 3. The virtual restrictions retain exactly the unmarked four-sets. -/
theorem virtual_restrictions_exact {X : Type} [DecidableEq X]
    (marked : Finset (Finset X)) (q : Finset X)
    (hm : ∀ s ∈ marked, s.card = 4) (hq : q.card = 4) :
    (∃ choose : Finset X → X, deletionChoice marked choose ∧ survives marked choose q) ↔
      q ∉ marked := by
  sorry

/-- The quartet constraint set retained by all virtual copies is the unmarked set. -/
theorem unmarked_constraints {X : Type} [DecidableEq X]
    (source marked : Finset (Finset X))
    (hm : ∀ s ∈ marked, s.card = 4) (hs : ∀ s ∈ source, s.card = 4)
    (candidate : Finset X → Prop) :
    (∀ choose : Finset X → X, deletionChoice marked choose →
      ∀ q ∈ source, survives marked choose q → candidate q) ↔
    (∀ q ∈ source, q ∉ marked → candidate q) := by
  sorry

/-- The width increase after pulling back a quotient bag is bounded by the total merge budget. -/
theorem bag_lift_width {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (project : V → W) (surj : Function.Surjective project) (bag : Finset W)
    (b : ℕ) (hbudget : Fintype.card V ≤ Fintype.card W + b) :
    (liftBag project bag).card ≤ bag.card + b := by
  sorry

/-- The unlabelled components recover source identifiers in the display graph. -/
theorem source_component_iff_owner {V I : Type} (G : SimpleGraph V) (L : Set V)
    (owner : V → I)
    (hbetween : ∀ a b, G.Adj a b → a ∉ L → b ∉ L → owner a = owner b)
    (hinside : ∀ a b, a ∉ L → b ∉ L → owner a = owner b → internalReach G L a b)
    (u v : V) (hu : u ∉ L) (hv : v ∉ L) :
    internalReach G L u v ↔ owner u = owner v := by
  sorry

end QuartetRepairChallenge
