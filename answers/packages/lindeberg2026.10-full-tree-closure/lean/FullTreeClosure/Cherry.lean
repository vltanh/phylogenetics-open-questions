module

public import FullTreeClosure.TreeBound

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev Cherry (H : Hierarchy X) :=
  {p : Label X // p.val.card = 2 ∧ p.val ∈ H.clusters}

namespace Cherry
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Hierarchy X} {x y : X} {p q : Label X} {s t : Finset X}

variable {c e : Cherry H}

def a (c : Cherry H) := Classical.choose (card_eq_two.mp c.property.1)
def b (c : Cherry H) := Classical.choose (Classical.choose_spec (card_eq_two.mp c.property.1))

lemma ab (c : Cherry H) : a c ≠ b c ∧ c.val.val = {a c,b c} :=
  Classical.choose_spec (Classical.choose_spec (card_eq_two.mp c.property.1))

lemma mem (c : Cherry H) : x ∈ c.val.val ↔ x = a c ∨ x = b c := by
  simp [(ab c).2]

lemma left_mem (c : Cherry H) : a c ∈ c.val.val := (mem _).mpr (.inl rfl)
lemma right_mem (c : Cherry H) : b c ∈ c.val.val := (mem _).mpr (.inr rfl)

lemma overlap (h : x ∈ c.val.val) (k : x ∈ e.val.val) : c = e := by
  have t := c.property.1.trans e.property.1.symm
  apply Subtype.ext
  apply Subtype.ext
  rcases nested c.property.2 e.property.2 h k with f|f
  · exact eq_of_subset_of_card_le f t.ge
  exact (eq_of_subset_of_card_le f t.le).symm

def First (H : Hierarchy X) (x : X) := ∃ c : Cherry H, x = a c

lemma not_first (c : Cherry H) : ¬ First H (b c) := by
  rintro ⟨e,k⟩
  obtain rfl := overlap (right_mem c) (k.symm ▸ left_mem e : b c ∈ e.val.val)
  exact (ab c).1 k.symm

variable [Fact (Fintype.card X ≠ 2)]

lemma above (c : Cherry H) :
    ∃ t ∈ H.clusters, c.val.val ⊂ t ∧ ∀ s ∈ H.clusters, c.val.val ⊂ s → t ⊆ s := by
  have k : univ ≠ c.val.val := by
    intro k
    exact (Fact.out : Fintype.card X ≠ 2) (card_univ.symm.trans ((congrArg card k).trans c.property.1))
  obtain ⟨t,h,f,j,a⟩ := cluster_min H c.val.val (has_point _) (fun s => s ≠ c.val.val) k
  refine ⟨t,h,Finset.ssubset_iff_subset_ne.mpr ⟨f,j.symm⟩,?_⟩
  exact fun s g e => a s g e.1 (Finset.ssubset_iff_subset_ne.mp e).2.symm

def parent (c : Cherry H) := Classical.choose (above c)

lemma parent_mem (c : Cherry H) : parent c ∈ H.clusters :=
  (Classical.choose_spec (above c)).1

lemma sub (c : Cherry H) : c.val.val ⊂ parent c := (Classical.choose_spec (above c)).2.1

lemma parent_min (c : Cherry H) (k : s ∈ H.clusters) (h : c.val.val ⊂ s) : parent c ⊆ s :=
  (Classical.choose_spec (above c)).2.2 _ k h

lemma outside_exists (c : Cherry H) : ∃ y ∈ parent c, y ∉ c.val.val ∧ ¬ First H y := by
  obtain ⟨y,hy,k⟩ := Finset.exists_of_ssubset (sub c)
  by_cases f : First H y
  · obtain ⟨e,rfl⟩ := f
    have j := left_mem e
    have s : e.val.val ⊆ parent c := by
      rcases nested e.property.2 (parent_mem c) j hy with l|l
      · exact l
      have m := card_lt_card (sub c)
      have n := card_le_card l
      have u := c.property.1
      have v := e.property.1
      omega
    refine ⟨b e,s (right_mem e),?_,not_first e⟩
    intro t
    obtain rfl := overlap t (right_mem e)
    exact k j
  exact ⟨_,hy,k,f⟩

def d (c : Cherry H) := Classical.choose (outside_exists c)

lemma anchor (c : Cherry H) : d c ∈ parent c ∧ d c ∉ c.val.val ∧ ¬ First H (d c) :=
  Classical.choose_spec (outside_exists c)

lemma across (h : x ∈ c.val.val) (k : y ∈ parent c) (j : y ∉ c.val.val) :
    edgeLabel x y ∈ wide H ∧ lca H (edgeLabel x y) = parent c := by
  let p := edgeLabel x y
  have lawp := law H p
  have meet (s : Finset X) (hs : s ∈ H.clusters) (l : p.val ⊆ s) : c.val.val ⊂ s := by
    obtain ⟨m,n⟩ := edge_sub.mp l
    have g : ¬ s ⊆ c.val.val := fun z => j (z n)
    exact ⟨(nested c.property.2 hs h m).resolve_right g,g⟩
  have ne : p.val ∉ H.clusters := by
    intro nh
    have u := card_lt_card (meet _ nh Subset.rfl)
    have := c.property.1
    have := p.property.2
    omega
  exact ⟨wide_of_nonmember ne,Subset.antisymm
    (lawp.2.2 _ (parent_mem _) (edge_sub.mpr ⟨(sub c).1 h,k⟩))
    (parent_min c lawp.1 (meet _ lawp.1 lawp.2.1))⟩

def omitted (c : Cherry H) := edgeLabel (a c) (d c)
def alternate (c : Cherry H) := edgeLabel (b c) (d c)

lemma omission (c : Cherry H) : omitted c ∈ wide H ∧ lca H (omitted c) = parent c :=
  across (left_mem c) (anchor _).1 (anchor _).2.1

lemma replacement (c : Cherry H) : alternate c ∈ wide H ∧ lca H (alternate c) = parent c :=
  across (right_mem c) (anchor _).1 (anchor _).2.1

lemma identifies (h : a c ∈ (omitted e).val) : c = e := by
  rcases edge_mem.mp h with f|f
  · exact overlap (left_mem c) (f.symm ▸ left_mem e : a c ∈ e.val.val)
  exact ((anchor e).2.2 ⟨c,f.symm⟩).elim

lemma omitted_inj : Function.Injective (omitted (H:=H)) := by
  intro c e k
  exact identifies (k ▸ (show a c ∈ (omitted c).val from edge_mem.mpr (.inl rfl)))

end
end Cherry

end FullTreeClosureDraft.Proof
