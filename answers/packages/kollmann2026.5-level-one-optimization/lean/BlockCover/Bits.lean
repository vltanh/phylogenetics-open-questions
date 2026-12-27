module

public import BlockCover.TwoValues

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

abbrev Dir := Option Bool
abbrev Tile := Dir × Dir
def allows (o : Dir) (b : Bool) : Prop := o = none ∨ o = some b
instance (o : Dir) (b : Bool) : Decidable (allows o b) := by unfold allows;infer_instance

def Complete (s : Finset Tile) : Prop :=
  ∀ i j : Bool, ∃ p ∈ s, allows p.1 i ∧ allows p.2 j

instance (s : Finset Tile) : Decidable (Complete s) := by unfold Complete;infer_instance

def first (s : Finset Tile) :=
  univ.filter fun i : Bool => ∃ p ∈ s, allows p.1 i ∧ p.2 ≠ none

def second (s : Finset Tile) :=
  univ.filter fun j : Bool => ∃ p ∈ s, p.1 ≠ none ∧ allows p.2 j

lemma cell (s : Finset Tile) (c : Complete s) :
    2 + (first s).card + (second s).card ≤ 2 * s.card := by
  by_cases big : 3 ≤ s.card
  · have u : (first s).card ≤ 2 := card_le_univ _
    have v : (second s).card ≤ 2 := card_le_univ _
    omega
  have pos : 0 < s.card := by
    obtain ⟨_,e,_⟩ := c true true
    exact card_pos.mpr ⟨_,e⟩
  by_cases two : s.card = 2
  · obtain ⟨p,q,n,rfl⟩ := card_eq_two.mp two
    have f : ∀ p q : Tile, p ≠ q → Complete {p,q} →
        2 + (first {p,q}).card + (second {p,q}).card ≤ 2 * ({p,q} : Finset Tile).card :=
      by decide +kernel
    exact f _ _ n c
  obtain ⟨p,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  have f : ∀ p : Tile, Complete {p} →
      2 + (first {p}).card + (second {p}).card ≤ 2 * ({p} : Finset Tile).card :=
    by decide +kernel
  exact f _ c

abbrev Slot (a m : ℕ) := Fin a × Fin m
abbrev Key (a m b n : ℕ) := Slot a m × Slot b n

variable {a b m n : ℕ} {Ω : Type}
def productValue (a m b n : ℕ) := (a*b + a + b)*m*n

lemma baseline (s : Key a m b n → Finset Tile)
    (c : ∀ i j, Complete (s (i,j)))
    (p : ∀ i k u, ∃ j, u ∈ first (s (i,j,k)))
    (q : ∀ k j v, ∃ i, v ∈ second (s ((i,k),j))) :
    productValue a m b n ≤ ∑ key, (s key).card := by
  let X := Key a m b n
  let A := Slot a m × Fin n × Bool
  let B := Fin m × Slot b n × Bool
  let f (x : X) := (first (s x)).image fun u => (x.1,x.2.2,u)
  let g (x : X) := (second (s x)).image fun v => (x.1.2,x.2,v)
  have l : (univ : Finset A) ⊆ univ.biUnion f := by
    rintro ⟨i,k,u⟩ _
    obtain ⟨j,e⟩ := p i k u
    exact mem_biUnion.mpr ⟨(i,j,k),mem_univ _,mem_image.mpr ⟨_,e,rfl⟩⟩
  have r : (univ : Finset B) ⊆ univ.biUnion g := by
    rintro ⟨k,j,v⟩ _
    obtain ⟨i,e⟩ := q k j v
    exact mem_biUnion.mpr ⟨((i,k),j),mem_univ _,mem_image.mpr ⟨_,e,rfl⟩⟩
  have low := (card_le_card l).trans card_biUnion_le
  have high := (card_le_card r).trans card_biUnion_le
  have z : ∑ x : X, (2 + (f x).card + (g x).card) ≤ ∑ x : X, 2 * (s x).card := by
    apply sum_le_sum
    intro i _
    exact le_trans (Nat.add_le_add (Nat.add_le_add_left card_image_le _) card_image_le)
      (cell (s i) (c i.1 i.2))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at z
  have eq : 2 * productValue a m b n =
      (univ : Finset X).card * 2 + (univ : Finset A).card + (univ : Finset B).card := by
    simp [A,B,X,Key,Slot,productValue]
    ring
  change productValue a m b n ≤ ∑ i : X, (s i).card
  omega

end Layers
end
end BlockCover
