module

public import NearStack.WitnessRules
public import NearStack.WitnessFive

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

open Witness

theorem witness_five_false_positive :
    witnessFive.Normal ∧ witnessFive.NoNearSiblings ∧ witnessFive.leaves.card = 5 ∧
      FullCandidate witnessFive 1 2 {4} ∧
      (∀ x ∈ witnessFive.leaves \ {1, 2}, witnessFive.HasTriple 1 2 x) ∧
      ¬ witnessFive.ReticCherry 1 2 := by
  refine ⟨normalFive.1,normalFive.2,by rw [leavesFive]; decide,five_test,
    fun _ hx => five_leaves hx,?_⟩
  intro h
  have hh := onlyFive _ _ h
  omega

theorem witness_seven_misses_cherries :
    witnessSeven.Normal ∧ witnessSeven.NoNearSiblings ∧ witnessSeven.leaves.card = 7 ∧
      (∀ a b, ¬ witnessSeven.Cherry a b) ∧
      (∀ a b, witnessSeven.ReticCherry a b ↔ (a = 4 ∨ a = 5) ∧ b = 6) ∧
      (∀ a b, witnessSeven.ReticCherry a b → ∀ W, ¬ FullCandidate witnessSeven a b W) := by
  refine ⟨normalSeven.1,normalSeven.2,by rw [leavesSeven]; decide,
    seven_no_cherry,seven_retic,?_⟩
  intro a b h
  obtain ⟨ha,rfl⟩ := onlySeven a b h
  exact seven_wrong ha

theorem witness_seven_rules (a c g : ℤ)
    (h : (a = 4 ∧ c = 5 ∧ g = -10) ∨ (a = 5 ∧ c = 4 ∧ g = -11)) :
    witnessSeven.OtherParent a 6 g ∧ witnessSeven.visible g = {c} ∧
    WeakCandidate witnessSeven a 6 {c} ∧
    (∀ x ∈ ({0,1,2,3} : Finset ℤ), witnessSeven.HasTriple c x a ↔ witnessSeven.HasTriple 6 x a) ∧
    (∀ x ∈ ({0,1,2,3} : Finset ℤ), ∀ y ∈ ({0,1,2,3} : Finset ℤ), x ≠ y →
      witnessSeven.HasTriple 6 x y → ¬ witnessSeven.HasTriple a x y → witnessSeven.HasTriple c x y) ∧
    (∀ x ∈ ({0,1,2,3} : Finset ℤ), witnessSeven.HasTriple a c x) ∧ witnessSeven.HasTriple a 0 6 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨left_parent,visible5,seven_weak (.inl ⟨rfl,rfl⟩),
      fun _ hx => ⟨fun _ => (witness56 hx).2.2,fun _ => (witness56 hx).2.1⟩,
      fun _ hx _ hy ne ht hn => (either_anchor hx hy ne ht).resolve_left hn,
      fun _ hx => witness45 hx,(witness46 (x := 0) (by decide)).1⟩
  exact ⟨right_parent,visible4,seven_weak (.inr ⟨rfl,rfl⟩),
    fun _ hx => ⟨fun _ => (witness46 hx).2.2,fun _ => (witness46 hx).2.1⟩,
    fun _ hx _ hy ne ht hn => (either_anchor hx hy ne ht).resolve_right hn,
    fun _ hx => tswap (witness45 hx),(witness56 (x := 0) (by decide)).1⟩

end NearStackProof
