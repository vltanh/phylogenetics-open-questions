module

public import ExplicitCover.Arrange

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {T U V : Tree} {F C : Family} {k x y z : ℕ} {A : Finset ℕ} {o : Orientation}

def index {α : Type} [Fintype α] (f : α → ℕ) (x : ℕ) :
    {i // f i = x} ≃ Fin (bag f x) :=
  Fintype.equivFinOfCardEq (by simp [bag,count,Nat.card_eq_fintype_card])

lemma ranks {α : Type} [Fintype α] (f : α → ℕ) :
    ∃ i : α → ℕ, (∀ j, i j < bag f (f j)) ∧ ∀ a b, f a = f b → i a = i b → a = b := by
  let i (j : α) := (index f (f j) ⟨j,rfl⟩).val
  refine ⟨i,fun j => (index f (f j) _).isLt,fun a b e hi => ?_⟩
  have aux (x y : ℕ) (h : x = y) (a : {i // f i = x}) (b : {i // f i = y})
      (w : (index f x a).val = (index f y b).val) : a.val = b.val := by
    subst y
    exact congrArg Subtype.val ((index _ _).injective (Fin.ext w))
  exact aux _ _ e _ _ hi

lemma local_numbers (g : Job C k → ℕ) :
    ∃ i : Job C k → ℕ,
    (∀ j, i j < bag g (g j)) ∧
    (∀ a b, g a = g b → i a = i b → a = b) ∧
    ∀ j, bag (forced g) (free g j) ≤ i (.inr j) := by
  obtain ⟨u,a,b⟩ := ranks (forced g)
  obtain ⟨v,c,d⟩ := ranks (free g)
  let i := Sum.elim u (fun j => bag (forced g) (free g j) + v j)
  refine ⟨i,?_,?_,fun j => Nat.le_add_right _ _⟩
  · rintro (j|j) <;> rw [bag_plus]
    · exact (a j).trans_le (Nat.le_add_right _ _)
    exact Nat.add_lt_add_left (c j) _
  rintro (j|j) (l|l) e h
  · exact congrArg Sum.inl (b _ _ e h)
  · have n := a j
    change forced g j = free g l at e
    rw [e] at n
    change u j = bag (forced g) (free g l) + v l at h
    omega
  · have n := a l
    change free g j = forced g l at e
    rw [← e] at n
    change bag (forced g) (free g j) + v j = u l at h
    omega
  change free g j = free g l at e
  change bag (forced g) (free g j) + v j = bag (forced g) (free g l) + v l at h
  rw [e] at h
  exact congrArg Sum.inr (d _ _ e (Nat.add_left_cancel h))

lemma supported {g : Job C k → ℕ} (m : Legal U V g) (s : Split U V C) (j : Job C k) :
    g j ∈ (fork U V).leaves := by
  rcases j with a|i
  · obtain ⟨x,hx,y,hy,h⟩ := s _ a.property
    have z : g (.inl a) ∈ a.val := m.1 a
    rw [h,mem_insert,mem_singleton] at z
    rw [fork_leaves]
    rcases z with z|z
    · rw [z]; exact mem_union_left _ hx
    rw [z]; exact mem_union_right _ hy
  exact m.2 i

lemma slots_here (d : Disjoint U.leaves V.leaves) (s : Split U V C)
    {R : Rows k} {e : Job C k ≃ Fin k} {g : Job C k → ℕ}
    (m : Layout U V C R e g) :
    ∃ f : Job C k → Slot k,
      Function.Injective f ∧ Legal U V (Prod.fst ∘ f) ∧
      (∀ j, demand C (f (.inr j)).1 ≤ (f (.inr j)).2.val) ∧
      (∀ j, bag (out (fork U V) R) (f j).1 ≤ (f j).2.val) ∧
      (∀ j, (f j).2.val < bag (L U R) (f j).1 + bag (Rgt V R) (f j).1) := by
  obtain ⟨i,n,a,r⟩ := local_numbers g
  let idx := fun j => bag (out (fork U V) R) (g j) + i j
  have lt (j) : idx j < bag (L U R) (g j) + bag (Rgt V R) (g j) := by
    rw [← m.balance]
    exact Nat.add_lt_add_left (n j) _
  have le (x) : x ∈ (fork U V).leaves →
      bag (L U R) x + bag (Rgt V R) x ≤ k := by
    rw [fork_leaves]
    have w (v : Fin k → ℕ) : bag v x ≤ k := by
      simp only [bag,count,Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
    intro hx
    rcases mem_union.mp hx with hx|hx
    · rw [missing (disjoint_left.mp d hx),add_zero];exact w _
    rw [missing (disjoint_right.mp d hx),zero_add];exact w _
  let f := fun j => (g j, (⟨idx j,(lt j).trans_le (le _ (supported m.legal s j))⟩ : Fin k))
  refine ⟨f,?_,m.legal,?_,fun j => Nat.le_add_right ..,lt⟩
  · intro j l he
    have he1 : g j = g l := congrArg Prod.fst he
    have he2 : idx j = idx l := congrArg (fun p => p.2.val) he
    unfold idx at he2
    rw [he1] at he2
    exact a j l he1 (Nat.add_left_cancel he2)
  intro j
  have b := m.balance (free g j)
  have c : demand C (free g j) + bag (free g) (free g j) ≤
      bag (L U R) (free g j) + bag (Rgt V R) (free g j) := by
    have h := m.legal.2 j
    rw [fork_leaves] at h
    rcases mem_union.mp h with h|h
    · exact ((m.capacity d).1 _ h).trans (Nat.le_add_right _ _)
    exact ((m.capacity d).2 _ h).trans (Nat.le_add_left _ _)
  rw [bag_plus] at b
  change demand C (free g j) ≤ bag (out (fork U V) R) (free g j) + i (.inr j)
  change bag (out (fork U V) R) (free g j) +
    (bag (forced g) (free g j) + bag (free g) (free g j)) = _ at b
  have := r j
  omega

end
end Pairs

end ExplicitCover
