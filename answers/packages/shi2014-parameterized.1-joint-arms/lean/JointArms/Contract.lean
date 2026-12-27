module
public import JointArms.Search
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointArms
open Finset
open scoped Classical

variable {X I C G H : Type}

theorem restrictValid {T : Profile X I} {U : Profile G I} {c : X → C} (g : G → X)
    (inj : Function.Injective g)
    (q : ∀ i x y z w, U.q i x y z w ↔ T.q i (g x) (g y) (g z) (g w))
    (r : ∀ i x y z, U.r i x y z ↔ T.r i (g x) (g y) (g z))
    (v : Valid T c) : Valid U (c ∘ g) := by
  constructor
  · intro x y z w d h a b
    obtain ⟨p,u⟩ := v.1 _ _ _ _ (inj.ne d) (inj.ne h) a b
    exact ⟨fun i j => (q i _ _ _ _).trans ((p i j).trans (q j _ _ _ _).symm),
      fun ne i => (q i _ _ _ _).mpr (u ne i)⟩
  intro x y z d h k a b i j
  exact (r i _ _ _).trans ((v.2 _ _ _ (inj.ne d) (inj.ne h) (inj.ne k) a b i j).trans
    (r j _ _ _).symm)

theorem expandValid {T : Profile X I} {U : Profile G I} {c : G → C} (f : X → G) (oriented : Bool)
    (q : ∀ i x y z w, x ≠ y → z ≠ w → (T.q i x y z w ↔
      if f x = f y ∨ f z = f w then
        f x ≠ f z ∧ f x ≠ f w ∧ f y ≠ f z ∧ f y ≠ f w
      else U.q i (f x) (f y) (f z) (f w)))
    (r : ∀ i x y z, x ≠ y → x ≠ z → y ≠ z → (T.r i x y z ↔
      if f x = f y ∨ f x = f z ∨ f y = f z then (oriented ∧ f x = f y) else U.r i (f x) (f y) (f z)))
    (v : Valid U c) : Valid T (c ∘ f) := by
  constructor
  · intro x y z w d k a b
    have t := fun i => q i x y z w d k
    by_cases h : f x = f y ∨ f z = f w
    · simp only [ite_eq_left h] at t
      refine ⟨fun i j => (t i).trans (t j).symm,?_⟩
      intro e i
      apply (t i).mpr
      change c (f x) ≠ c (f z) at e
      change c (f x) = c (f y) at a
      change c (f z) = c (f w) at b
      grind
    simp only [ite_eq_right h] at t
    obtain ⟨l,r⟩ := v.1 _ _ _ _ (not_or.mp h).1 (not_or.mp h).2 a b
    exact ⟨fun i j => (t i).trans ((l i j).trans (t j).symm),fun e i => (t i).mpr (r e i)⟩
  intro x y z d h k a b i j
  change T.r i x y z ↔ T.r j x y z
  rw [r i x y z d h k,r j x y z d h k]
  split
  · rfl
  rename_i ne
  push Not at ne
  exact v.2 _ _ _ ne.1 ne.2.1 ne.2.2 a b i j

theorem restrictOrder [Fintype X] [Fintype G] (c : X → C) (g : G → X) :
    order univ (c ∘ g) ≤ order univ c := by
  unfold order
  rw [← image_image]
  exact card_le_card (image_mono c (subset_univ _))

theorem expandOrder [Fintype X] [Fintype G] (c : G → C) (f : X → G)
    (sur : Function.Surjective f) : order univ (c ∘ f) = order univ c := by
  have full : univ.image f = univ := by
    ext x
    simpa using sur x
  unfold order
  rw [← image_image,full]

end JointArms
