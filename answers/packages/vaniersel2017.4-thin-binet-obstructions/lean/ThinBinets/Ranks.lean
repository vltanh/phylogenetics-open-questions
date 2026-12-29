module

public import ThinBinets.Types

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X : Type} [Fintype X]

theorem rank_lt (f : X → ℕ) (x : X) : Rank f x < Fintype.card X := by
  unfold Rank
  rw [← card_univ]
  exact card_lt_card ⟨filter_subset _ _,fun h => by simpa using h (mem_univ x)⟩

theorem rank_inc {f : X → ℕ} {x y : X} (h : f x < f y) : Rank f x < Rank f y := by
  apply card_lt_card
  refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ a,((mem_filter.mp ha).2.trans h)⟩,?_⟩
  intro no
  have e := (mem_filter.mp (no (mem_filter.mpr ⟨mem_univ x,h⟩))).2
  exact (lt_irrefl _ e)

theorem rank_iff (f : X → ℕ) (x y : X) : Rank f x < Rank f y ↔ f x < f y := by
  refine ⟨fun h => ?_,rank_inc⟩
  by_contra no
  rcases lt_or_eq_of_le (le_of_not_gt no) with h'|h'
  · exact (not_lt_of_ge (rank_inc h').le h)
  · simp [Rank,h'] at h

theorem rank_injective {f : X → ℕ} (h : Injective f) : Injective (Rank f) := by
  intro x y e
  apply h
  rcases lt_trichotomy (f x) (f y) with l|l|l
  · exact ((rank_inc l).ne e).elim
  · exact l
  · exact ((rank_inc l).ne e.symm).elim

def concatenate (left : X → Bool) (reverse : Bool) (f g : X → ℕ) (x : X) :=
  if left x then Rank f x + (if reverse then Fintype.card X else 0)
  else Rank g x + (if reverse then 0 else Fintype.card X)

theorem concat_inj (l : X → Bool) (r : Bool) {f g : X → ℕ} (a : Injective f)
    (b : Injective g) : Injective (concatenate l r f g) := by
  intro x y h
  have ax := rank_lt f x
  have bx := rank_lt g x
  have ay := rank_lt f y
  have by' := rank_lt g y
  cases h₁ : l x <;> cases h₂ : l y <;> cases r <;>
    simp [concatenate,h₁,h₂] at h
  all_goals first | exact rank_injective a h | exact rank_injective b h | omega

/-- `lem:twin` Two linear orders determine every pair label of a split plan. -/
theorem orders (t : Plan X) : ∃ f g : X → ℕ, Represents t f g := by
  induction t with
  | tips =>
    let f : X → ℕ := fun x => (Fintype.equivFin X x).val
    have a : Injective f := Fin.val_injective.comp (Fintype.equivFin X).injective
    refine ⟨f,fun x => Fintype.card X - f x,a,?_,?_⟩
    · intro x y h
      apply a
      have hx : f x < Fintype.card X := (Fintype.equivFin X x).isLt
      have hy : f y < Fintype.card X := (Fintype.equivFin X y).isLt
      dsimp only at h
      omega
    · intro x y
      simp only [Plan.call,comparePair]
      split_ifs <;> first | rfl | omega
  | split s l a b ha hb =>
    obtain ⟨f,g,af,ag,am⟩ := ha
    obtain ⟨u,v,bu,bv,bm⟩ := hb
    refine ⟨concatenate l false f u,concatenate l (!s) g v,
      concat_inj _ _ af bu,concat_inj _ _ ag bv,?_⟩
    intro x y
    have ax := rank_lt f x
    have bx := rank_lt u x
    have ay := rank_lt f y
    have by' := rank_lt u y
    have cx := rank_lt g x
    have dx := rank_lt v x
    have cy := rank_lt g y
    have dy := rank_lt v y
    cases h₁ : l x <;> cases h₂ : l y <;> cases s <;>
      simp [Plan.call,h₁,h₂,am,bm,concatenate,comparePair,rank_iff]
    all_goals split_ifs <;> first | rfl | omega

end
end ThinBinets
