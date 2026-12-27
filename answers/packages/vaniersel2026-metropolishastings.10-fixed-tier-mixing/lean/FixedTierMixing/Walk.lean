module

public import FixedTierMixing.RouteDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} {N : V → Finset V} {l d : ℕ} {x y z : V} {S T : Finset V}

lemma reach_extend (w : Reach N S l x y) : Reach N S (l+1) x y := by
  induction w with
  | same => exact .same
  | cons hx hy _ ih => exact .cons hx hy ih

lemma reach_mono (w : Reach N S l x y) (sub : S ⊆ T) : Reach N T l x y := by
  induction w with
  | same => exact .same
  | cons hx hy _ ih => exact .cons (sub hx) hy ih

lemma reach_erase [DecidableEq V] (w : Reach N S l x y) (z : V) :
    Reach N (S.erase z) l x y ∨ Reach N S l z y := by
  induction w with
  | same => exact .inl .same
  | @cons l x u y hx hu w ih =>
    by_cases e : x = z
    · subst x
      exact .inr (.cons hx hu w)
    rcases ih with sub|rest
    · exact .inl (.cons (mem_erase.mpr ⟨e,hx⟩) hu sub)
    exact .inr (reach_extend rest)

variable [Fintype V]

lemma reach_append (w : Reach N univ l x y) (step : z ∈ N y) :
    Reach N univ (l+1) x z := by
  induction w with
  | same => exact .cons (mem_univ _) step .same
  | cons hx hy _ ih => exact .cons hx hy (ih step)

lemma reverse_reach (g : MoveGraph N d) (w : Reach N univ l x y) :
    Reach N univ l y x := by
  induction w with
  | same => exact .same
  | cons _ hy _ ih => exact reach_append ih (g.symm _ _ hy)

variable [DecidableEq V]

lemma in_ball (w : Reach N univ l x y) : y ∈ ball N l x := by
  induction w with
  | @same l x =>
    cases l with
    | zero => exact mem_singleton_self _
    | succ l => exact mem_insert_self ..
  | @cons l x u y _ hu _ ih =>
    rw [ball]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,ih⟩)

lemma reach_ball (w : Reach N univ l x y) : Reach N (ball N l x) l x y := by
  induction w with
  | same => exact .same
  | @cons l x u y _ hu _ ih =>
    rw [ball]
    refine .cons (mem_insert_self ..) hu (reach_mono ih ?_)
    exact fun _ hz => mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu,hz⟩)

lemma of_ball (h : y ∈ ball N l x) : Reach N univ l x y := by
  induction l generalizing x with
  | zero =>
    rw [ball,mem_singleton] at h
    subst y
    exact .same
  | succ l ih =>
    rw [ball,mem_insert] at h
    rcases h with rfl|h
    · exact .same
    obtain ⟨u,hu,h'⟩ := mem_biUnion.mp h
    exact .cons (mem_univ _) hu (ih h')

lemma ball_symm (g : MoveGraph N d) (x y : V) (h : y ∈ ball N l x) :
    x ∈ ball N l y := in_ball (reverse_reach g (of_ball h))

end FixedTierMixing.Proof
