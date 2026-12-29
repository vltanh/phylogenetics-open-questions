module

public import ExplicitCover.Defs

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset

namespace Layers

abbrev Family := Set (Finset ℕ)

def Peak (C : Family) (A : Finset ℕ) := ∀ B ∈ C, B ⊆ A

structure Chain (X : Finset ℕ) (C : Family) : Prop where
  sub : ∀ A ∈ C, A ⊆ X
  comp : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A
  sizes : ∃ l : ℕ, ∀ j, (∃ A ∈ C, A.card = j) ↔ l ≤ j ∧ j+l ≤ X.card

variable {C : Family} {A B X : Finset ℕ} {x l : ℕ} {t : Prop}

def next (C : Family) (x : ℕ) (t : Prop) : Family :=
  {A | A.erase x ∈ C ∧ ((x ∈ A ∧ ¬Peak C (A.erase x)) ↔ t)}

lemma erase_sub (h : A ⊆ insert x X) : A.erase x ⊆ X := by
  intro y hy
  obtain ⟨ne,e⟩ := mem_erase.mp hy
  exact (mem_insert.mp (h e)).resolve_left ne

lemma lift_sub (h : A.erase x ⊆ X) : A ⊆ insert x X := by
  intro y hy
  by_cases n : y = x
  · exact mem_insert.mpr (.inl n)
  exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨n,hy⟩)))

lemma keep (ab : A.erase x ⊆ B.erase x) (k : x ∈ A → x ∈ B) : A ⊆ B := by
  intro y hy
  by_cases n : y = x
  · subst y;exact k hy
  exact (mem_erase.mp (ab (mem_erase.mpr ⟨n,hy⟩))).2

lemma compare (q : Chain X C) (a : A ∈ next C x t) (b : B ∈ next C x t) :
    A ⊆ B ∨ B ⊆ A := by
  by_cases h : x ∈ A
  · by_cases k : x ∈ B
    · exact (q.comp _ a.1 _ b.1).imp (fun e => keep e (fun _ => k))
        (fun e => keep e (fun _ => h))
    have u : Peak C (A.erase x) := by
      by_contra bad
      exact k (b.2.mpr (a.2.mp ⟨h,bad⟩)).1
    exact .inr (keep (u _ b.1) (fun _ => h))
  by_cases k : x ∈ B
  · have u : Peak C (B.erase x) := by
      by_contra bad
      exact h (a.2.mpr (b.2.mp ⟨k,bad⟩)).1
    exact .inl (keep (u _ a.1) (fun _ => k))
  exact (q.comp _ a.1 _ b.1).imp (fun e => keep e (fun f => (h f).elim))
    (fun e => keep e (fun f => (k f).elim))

variable (q : Chain X C)
    (r : ∀ j, (∃ A ∈ C, A.card = j) ↔ l ≤ j ∧ j+l ≤ X.card)

include r in
lemma bounds (a : A ∈ C) : l ≤ A.card ∧ A.card+l ≤ X.card :=
  (r _).mp ⟨A,a,rfl⟩

include q r in
lemma peak_iff (a : A ∈ C) : Peak C A ↔ A.card+l = X.card := by
  have u := bounds r a
  constructor
  · intro h
    by_contra bad
    obtain ⟨B,b,k⟩ := (r (A.card+1)).mpr (by omega)
    have := card_le_card (h B b)
    omega
  intro e B b
  rcases q.comp _ b _ a with h|h
  · exact h
  have t := bounds r b
  exact (eq_of_subset_of_card_le h (by omega)).ge

include q r in
lemma side (hx : x ∉ X) : Chain (insert x X) (next C x True) := by
  refine ⟨fun _ a => lift_sub (q.sub _ a.1),fun _ a _ b => compare q a b,l+1,?_⟩
  intro j
  rw [card_insert_of_notMem hx]
  constructor
  · rintro ⟨A,a,rfl⟩
    obtain ⟨h,k⟩ := a.2.mpr trivial
    have e := card_erase_add_one h
    have d := bounds r a.1
    have ne := mt (peak_iff q r a.1).mpr k
    omega
  rintro ⟨u,w⟩
  obtain ⟨A,a,e⟩ := (r (j-1)).mpr (by omega)
  have n : x ∉ A := fun k => hx (q.sub _ a k)
  refine ⟨insert x A,?_,by rw [card_insert_of_notMem n];omega⟩
  simp [next,erase_insert n,a,peak_iff q r a]
  omega

include q r in
lemma main (hx : x ∉ X) (present : C.Nonempty) : Chain (insert x X) (next C x False) := by
  refine ⟨fun _ a => lift_sub (q.sub _ a.1),fun _ a _ b => compare q a b,l,?_⟩
  intro j
  rw [card_insert_of_notMem hx]
  constructor
  · rintro ⟨A,a,rfl⟩
    have d := bounds r a.1
    by_cases m : x ∈ A
    · have := card_erase_add_one m;omega
    rw [erase_eq_of_notMem m] at d
    omega
  rintro ⟨u,w⟩
  by_cases j0 : j+l ≤ X.card
  · obtain ⟨A,a,e⟩ := (r j).mpr ⟨u,j0⟩
    have n : x ∉ A := fun k => hx (q.sub _ a k)
    exact ⟨A,by simp [next,n,a],e⟩
  obtain ⟨D,d⟩ := present
  have := bounds r d
  obtain ⟨A,a,e⟩ := (r (j-1)).mpr (by omega)
  have n : x ∉ A := fun k => hx (q.sub _ a k)
  refine ⟨insert x A,?_,by rw [card_insert_of_notMem n];omega⟩
  simp [next,erase_insert n,a,peak_iff q r a]
  omega

end Layers

end ExplicitCover
