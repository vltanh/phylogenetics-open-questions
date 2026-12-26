module

public import SplitRecall.TreeSize

open scoped Classical

@[expose] public section

namespace SplitRecall.Shape

open Finset


variable {α : Type*} [DecidableEq α]
variable {X Y A B C D J : Finset α} {S T : Clades α} {x y : α}


def expand (x : α) (J A : Finset α) := if J ⊆ A then insert x A else A

def graft (x : α) (J : Finset α) (T : Clades α) :=
  insert {x} (insert J (T.image (expand x J)))

theorem graft_drop (t : Tree X S) (hx : x ∈ X) (d : Duplicate x S J) :
    graft x J (drop x S) = S := by
  have eq (A : Finset α) (ha : A ∈ S) (ka : A ≠ {x}) (n : A ≠ J) :
      expand x J (A.erase x) = A := by
    unfold expand
    by_cases h : x ∈ A
    · rw [ite_eq_left (d.under t ha h ka),insert_erase h]
    rw [erase_eq_of_notMem h]
    have u : ¬ J ⊆ A := by
      intro le
      obtain ⟨y,hy⟩ := t.pos _ d.2.1
      rcases t.nested _ ha _ d.2.2 with s|s|s
      · apply n
        exact Subset.antisymm (fun a k => (mem_insert.mp (s k)).resolve_left
          (fun e => h (e ▸ k))) le
      · exact h (s (mem_insert_self _ _))
      exact disjoint_left.mp s (le hy) (mem_insert_of_mem hy)
    simp [u]
  refine Subset.antisymm (insert_subset (t.tip _ hx) (insert_subset d.2.1 ?_)) ?_
  · intro D h
    obtain ⟨U,hu,rfl⟩ := mem_image.mp h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
    by_cases n : A=J
    · subst A
      simpa [expand,erase_eq_of_notMem d.1] using d.2.2
    obtain ⟨ka,sa⟩ := mem_erase.mp ha
    rwa [eq A sa ka n]
  intro A ha
  by_cases k : A={x}
  · exact mem_insert.mpr (.inl k)
  by_cases g : A=J
  · exact mem_insert_of_mem (mem_insert.mpr (.inl g))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨_,
    mem_image_of_mem _ (mem_erase.mpr ⟨k,ha⟩),eq A ha k g⟩))

def within (T : Clades α) (C : Finset α) := T.filter (fun D => D ⊆ C)

theorem within_bound (t : Tree X T) (hc : C ∈ T) :
    (within T C).card + 1 ≤ 2*C.card := by
  apply tree_size
  constructor
  · exact mem_filter.mpr ⟨hc,Subset.rfl⟩
  · exact fun x hx => mem_filter.mpr ⟨t.tip _ (t.sub _ hc hx),singleton_subset_iff.mpr hx⟩
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ h => t.pos _ (mem_filter.mp h).1
  exact fun _ h _ k => t.nested _ (mem_filter.mp h).1 _ (mem_filter.mp k).1

variable [Fintype α]

noncomputable def refinements (X : Finset α) (S : Clades α) : Finset (Clades α) :=
  univ.filter fun T => Full X T ∧ S ⊆ T

@[simp] theorem refined :
    T ∈ refinements X S ↔ Full X T ∧ S ⊆ T := by simp [refinements]

theorem ref_cover (t : Tree X S) (hx : x ∈ C) (bt : Bottom S C) :
    refinements X S ⊆ (refinements (X.erase x) (drop x S)).biUnion
      (fun T => (within T (C.erase x)).image fun J => graft x J T) := by
  intro U hu
  obtain ⟨f,sub⟩ := refined.mp hu
  have xx := t.sub _ bt.mem hx
  obtain ⟨g,J,d⟩ := f.reduced xx (bt.size.trans (card_le_card (t.sub _ bt.mem)))
  have dd : drop x S ⊆ drop x U := image_mono _ (erase_subset_erase _ sub)
  have sh : J ≠ {x} := fun e => d.1 (e.symm ▸ mem_singleton_self x)
  have mem : J ∈ drop x U := mem_image.mpr
    ⟨J,mem_erase.mpr ⟨sh,d.2.1⟩,erase_eq_of_notMem d.1⟩
  exact mem_biUnion.mpr ⟨_,refined.mpr ⟨g,dd⟩,mem_image.mpr
    ⟨_,mem_filter.mpr ⟨mem,d.inside f.toTree (sub bt.mem) hx bt.size⟩,
      graft_drop f.toTree xx d⟩⟩

theorem ref_step (t : Tree X S) (hx : x ∈ C) (bt : Bottom S C) :
    (refinements X S).card ≤ (refinements (X.erase x) (drop x S)).card * (2*C.card-3) := by
  let R := refinements (X.erase x) (drop x S)
  refine ((card_le_card (ref_cover t hx bt)).trans card_biUnion_le).trans ?_
  have h (T : Clades α) (hT : T ∈ R) :
      ((within T (C.erase x)).image fun J => graft x J T).card ≤ 2*C.card-3 := by
    obtain ⟨g,sub⟩ := refined.mp hT
    have hc : C.erase x ∈ T :=
      sub (mem_image_of_mem _ (mem_erase.mpr ⟨top_ne bt.size _,bt.mem⟩))
    have b := within_bound g.toTree hc
    rw [card_erase_of_mem hx] at b
    exact card_image_le.trans (by omega)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

end SplitRecall.Shape
