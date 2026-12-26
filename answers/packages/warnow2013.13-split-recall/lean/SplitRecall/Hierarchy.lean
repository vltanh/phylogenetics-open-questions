module

public import SplitRecall.Defs

open scoped Classical

@[expose] public section

namespace SplitRecall.Shape

open Finset

abbrev Clades (α : Type*) := Finset (Finset α)

variable {α : Type*} [DecidableEq α]
variable {X Y A B C D J : Finset α} {S T : Clades α} {x y : α}


structure Tree (X : Finset α) (S : Clades α) : Prop where
  top : X ∈ S
  tip : ∀ x ∈ X, ({x} : Finset α) ∈ S
  sub : ∀ A ∈ S, A ⊆ X
  pos : ∀ A ∈ S, A.Nonempty
  nested : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def drop (x : α) (S : Clades α) := (S.erase {x}).image (fun A => A.erase x)

def Duplicate (x : α) (S : Clades α) (A : Finset α) :=
  x ∉ A ∧ A ∈ S ∧ insert x A ∈ S

theorem nonempty_erase (t : Tree X S) (h : A ∈ S) (k : A ≠ {x}) : (A.erase x).Nonempty := by
  by_contra! e
  have s : A ⊆ {x} := by
    intro y hy
    exact mem_singleton.mpr (by_contra fun a => notMem_empty y
      (e ▸ mem_erase.mpr ⟨a,hy⟩))
  exact k (eq_of_subset_of_card_le s (by rw [card_singleton]; exact card_pos.mpr (t.pos _ h)))

omit [DecidableEq α] in
theorem top_ne (k : 2 ≤ X.card) (x : α) : X ≠ {x} := by
  rintro rfl; simp at k

theorem Tree.dropped (t : Tree X S) (k : 2 ≤ X.card) (x : α) :
    Tree (X.erase x) (drop x S) := by
  constructor
  · exact mem_image_of_mem _ (mem_erase.mpr ⟨top_ne k x,t.top⟩)
  · intro y hy
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    exact mem_image.mpr ⟨{y},mem_erase.mpr ⟨by simp [ne],t.tip _ h⟩,
      erase_eq_of_notMem (by simp [Ne.symm ne])⟩
  · intro A h
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    exact erase_subset_erase _ (t.sub _ (mem_erase.mp hb).2)
  · intro A h
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    exact nonempty_erase t (mem_erase.mp hb).2 (mem_erase.mp hb).1
  intro A h B g
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  obtain ⟨B,hb,rfl⟩ := mem_image.mp g
  rcases t.nested A (mem_erase.mp ha).2 B (mem_erase.mp hb).2 with a|b|d
  · exact .inl (erase_subset_erase x a)
  · exact .inr (.inl (erase_subset_erase x b))
  exact .inr (.inr (d.mono (erase_subset _ _) (erase_subset _ _)))

theorem Duplicate.under (t : Tree X S) (d : Duplicate x S J)
    (h : A ∈ S) (z : x ∈ A) (k : A ≠ {x}) : J ⊆ A.erase x := by
  rcases t.nested _ d.2.2 _ h with p|p|p
  case inr.inr => exact False.elim (disjoint_left.mp p (mem_insert_self _ _) z)
  · simpa [erase_insert d.1] using erase_subset_erase x p
  obtain ⟨y,hy⟩ := nonempty_erase t h k
  obtain ⟨ne,yA⟩ := mem_erase.mp hy
  have yJ := (mem_insert.mp (p yA)).resolve_left ne
  rcases t.nested _ d.2.1 _ h with s|s|s
  · exact fun _ k => mem_erase.mpr ⟨fun e => d.1 (e ▸ k),s k⟩
  · exact False.elim (d.1 (s z))
  exact False.elim (disjoint_left.mp s yJ yA)

theorem Duplicate.unique (t : Tree X S) (a : Duplicate x S A) (b : Duplicate x S B) :
    A = B := by
  have le {U V : Finset α} (u : Duplicate x S U) (v : Duplicate x S V) :
      U ⊆ V := by
    have k : insert x V ≠ {x} := by
      obtain ⟨y,hy⟩ := t.pos _ v.2.1
      have ne : y ≠ x := fun e => v.1 (e ▸ hy)
      intro e
      exact ne (mem_singleton.mp (e ▸ mem_insert_of_mem hy))
    simpa [erase_insert v.1] using u.under t v.2.2 (mem_insert_self _ _) k
  exact Subset.antisymm (le a b) (le b a)

theorem collision (h : A ∈ S) (k : B ∈ S) (ne : A ≠ B)
    (eq : A.erase x = B.erase x) :
    Duplicate x S (A.erase x) ∧ (A = A.erase x ∨ B = A.erase x) := by
  have l (f : x ∈ A) (g : x ∈ B) : False := by
    apply ne; rw [← insert_erase f,eq,insert_erase g]
  by_cases f : x ∈ A
  · have z := erase_eq_of_notMem (show x ∉ B from l f)
    exact ⟨⟨notMem_erase _ _,by rwa [eq,z],by rwa [insert_erase f]⟩,.inr (eq.trans z).symm⟩
  have z := erase_eq_of_notMem f
  have g : x ∈ B := by
    by_contra e
    exact ne (z.symm.trans (eq.trans (erase_eq_of_notMem e)))
  exact ⟨⟨notMem_erase _ _,by rwa [z],by rwa [eq,insert_erase g]⟩,.inl z.symm⟩

theorem no_collision (t : Tree X S) (hx : x ∈ X)
    (no : ¬ ∃ J, Duplicate x S J) : (drop x S).card + 1 = S.card := by
  have inject : Set.InjOn (fun A : Finset α => A.erase x) (S.erase {x}) := by
    intro A ha B hb eq
    exact by_contra fun ne => no ⟨_,(collision (mem_erase.mp ha).2 (mem_erase.mp hb).2 ne eq).1⟩
  rw [drop,card_image_of_injOn inject,card_erase_add_one (t.tip _ hx)]

theorem collision_count (t : Tree X S) (hx : x ∈ X) (d : Duplicate x S J) :
    (drop x S).card + 2 = S.card := by
  have shr : J ≠ {x} := fun e => d.1 (e.symm ▸ mem_singleton_self x)
  let R := (S.erase {x}).erase J
  have inject : Set.InjOn (fun A : Finset α => A.erase x) R := by
    intro A ha B hb eq
    obtain ⟨a,h⟩ := mem_erase.mp ha
    obtain ⟨b,k⟩ := mem_erase.mp hb
    by_contra ne
    obtain ⟨c,r⟩ := collision (mem_erase.mp h).2 (mem_erase.mp k).2 ne eq
    have e := c.unique t d
    exact r.elim (fun j => a (j.trans e)) (fun j => b (j.trans e))
  have e : drop x S = R.image (fun A => A.erase x) := by
    apply Subset.antisymm _ (image_mono _ (erase_subset _ _))
    intro A h
    obtain ⟨U,hu,rfl⟩ := mem_image.mp h
    by_cases h : U=J
    · subst U
      have k : insert x J ≠ J := fun e => d.1 (e ▸ mem_insert_self _ _)
      have not : insert x J ≠ {x} := by
        obtain ⟨y,hy⟩ := t.pos _ d.2.1
        intro eq
        have yx : y = x := mem_singleton.mp (eq ▸ mem_insert_of_mem hy)
        exact d.1 (yx ▸ hy)
      exact mem_image.mpr ⟨insert x J,mem_erase.mpr ⟨k,mem_erase.mpr ⟨not,d.2.2⟩⟩,
        (erase_insert d.1).trans (erase_eq_of_notMem d.1).symm⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨h,hu⟩)
  rw [e,card_image_of_injOn inject]
  have a := card_erase_add_one (mem_erase.mpr (And.intro shr d.2.1))
  have b := card_erase_add_one (t.tip _ hx)
  unfold R
  omega

end SplitRecall.Shape
