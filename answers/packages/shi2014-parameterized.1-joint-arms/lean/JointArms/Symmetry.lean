module
public import JointArms.Short
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointArms
open Finset
open scoped Classical

variable {X I C G H : Type}

theorem relabel {T : Profile X I} {c : X → C} {a b : X}
    (e : X ≃ X) (m : e a = b) (same : SameAfter T a e)
    (h : Valid T c) (s : Alone c b) :
    Valid T (c ∘ e) ∧ Alone (c ∘ e) a := by
  have iso : Alone (c ∘ e) a := by
    intro x hx
    apply e.injective
    rw [m]
    apply s
    rw [← m]
    exact hx
  have avoid {x y : X} (d : x ≠ y) (t : c (e x) = c (e y)) : x ≠ a ∧ y ≠ a := by
    constructor
    · rintro rfl
      exact d (iso y t.symm).symm
    rintro rfl
    exact d (iso x t)
  refine ⟨⟨?_,?_⟩,iso⟩
  · intro x y z w d g u v
    obtain ⟨hx,hy⟩ := avoid d u
    obtain ⟨hz,hw⟩ := avoid g v
    have f := same.1 x y z w hx hy hz hw
    obtain ⟨l,r⟩ := h.1 _ _ _ _ (e.injective.ne d) (e.injective.ne g) u v
    exact ⟨fun i j => (f i).trans ((l i j).trans (f j).symm),
      fun k i => (f i).mpr (r k i)⟩
  intro x y z d g t u v i j
  obtain ⟨hx,hy⟩ := avoid d u
  have f := same.2 x y z hx hy (avoid g v).2
  have r := h.2 _ _ _ (e.injective.ne d) (e.injective.ne g) (e.injective.ne t) u v
  exact (f i).trans ((r i j).trans (f j).symm)

theorem singletonChoice [Fintype X] {S : I → Set (Set X)} {c : X → C} {a b : X}
    {oriented : Bool} (m : ∀ i, Short (S i) a b ∧ Short (S i) b a)
    (v : Valid (profile S oriented) c) (s : Alone c a ∨ Alone c b) :
    ∃ f : X → C, Valid (profile S oriented) f ∧ Alone f a ∧ order univ f = order univ c := by
  rcases s with l|r
  · exact ⟨c,v,l,rfl⟩
  let e := Equiv.swap a b
  obtain ⟨h,k⟩ := relabel e (Equiv.swap_apply_left a b) (shortPath oriented m) v r
  refine ⟨_,h,k,?_⟩
  have eq : univ.image e = univ := by
    ext x
    exact iff_of_true (mem_image.mpr ⟨e.symm x,mem_univ _,e.apply_symm_apply x⟩) (mem_univ _)
  unfold order
  rw [← image_image,eq]

theorem degree {X : Type} [Fintype X] (s : Finset X) (f : X → I → G) (i : I) :
    (s.image fun x => f x i).card ≤ order s f := by
  rw [order, ← Function.comp_def (fun t : I → G => t i) f, ← image_image]
  exact card_image_le

end JointArms
