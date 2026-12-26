module
public import BackboneDegree.Criterion
@[expose] public noncomputable section
namespace BackboneDegree
open Finset Shape
open scoped Classical
variable {α : Type} [DecidableEq α] {s u v : Finset α} {x y : α}
  {key : α → ℕ} {P : Finset α → Prop} {t l b : Shape α}


abbrev Trees (key : α → ℕ) (s : Finset α) (P : Finset α → Prop) :=
  {t : Shape α // treeOK key s P t}

def leads (key : α → ℕ) (s u : Finset α) : Prop :=
  ∃ a ∈ s, ∀ b ∈ u, key a < key b

def halves (s : Finset α) (a : α) := s.powerset.filter fun u => a ∈ u ∧ u ≠ s

theorem half_iff : u ∈ halves s x ↔ u ⊂ s ∧ x ∈ u := by
  simp [halves,ssubset_iff_subset_ne,and_assoc,and_comm,and_left_comm]

theorem root_mem : taxa t ∈ t.clades := by
  cases t <;> simp [taxa,labels,clades]

theorem treeOK.root (h : treeOK key s P t) : P s := h.1.2.1 ▸ h.2 _ root_mem

theorem treeOK.leaves (h : treeOK key s P t) : taxa t = s := h.1.2.1

theorem tip_ok (h : P {x}) : treeOK key {x} P (.tip x) := by
  simp [treeOK,Topology,labels,ordered,clades,h]

theorem order_fork : (Shape.fork l b).ordered key ↔
    l.ordered key ∧ b.ordered key ∧ leads key (taxa l) (taxa b) := by
  simp [ordered,leads,taxa]

theorem tree_fork : treeOK key s P (.fork l b) ↔
    treeOK key (taxa l) P l ∧ treeOK key (taxa b) P b ∧ Disjoint (taxa l) (taxa b) ∧
      taxa l ∪ taxa b = s ∧ leads key (taxa l) (taxa b) ∧ P s := by
  unfold treeOK Topology
  rw [fork_nodup,order_fork,clades]
  change (_ ∧ taxa (.fork l b) = s ∧ _) ∧
    (∀ a ∈ taxa (.fork l b) :: (l.clades ++ b.clades), P a) ↔ _
  rw [taxa_fork]
  simp only [show l.labels.toFinset = taxa l from rfl,show b.labels.toFinset = taxa b from rfl,
    List.mem_cons,List.mem_append]
  grind

theorem treeOK.join (hl : treeOK key u P l) (hb : treeOK key v P b)
    (hd : Disjoint u v) (he : u ∪ v = s) (ho : leads key u v) (hp : P s) :
    treeOK key s P (.fork l b) := by
  rw [tree_fork,hl.leaves,hb.leaves]
  exact ⟨hl,hb,hd,he,ho,hp⟩

omit [DecidableEq α] in
theorem leads.asymm (h : leads key s u) : ¬leads key u s := by
  obtain ⟨x,hx,lt⟩ := h
  rintro ⟨y,hy,lt'⟩
  exact (lt y hy).not_ge (lt' x hx).le

theorem order_cases (h : Set.InjOn key (↑s : Set α))
    (hu : u.Nonempty) (hv : v.Nonempty) (hd : Disjoint u v) (he : u ∪ v = s) :
    leads key u v ∨ leads key v u := by
  obtain ⟨a,ha,ma⟩ := exists_min_image u key hu
  obtain ⟨b,hb,mb⟩ := exists_min_image v key hv
  have ne : key a ≠ key b := fun e =>
    disjoint_left.mp hd ha ((h (he ▸ mem_union_left _ ha) (he ▸ mem_union_right _ hb) e).symm ▸ hb)
  rcases ne.lt_or_gt with lt|lt
  · exact .inl ⟨a,ha,fun x hx => lt_of_lt_of_le lt (mb x hx)⟩
  exact .inr ⟨b,hb,fun x hx => lt_of_lt_of_le lt (ma x hx)⟩

theorem smaller_left (hu : u.Nonempty) (hd : Disjoint u v) (he : u ∪ v = s) :
    v ⊂ s := by
  subst s
  obtain ⟨a,ha⟩ := hu
  exact (ssubset_iff_of_subset subset_union_right).mpr
    ⟨a,mem_union_left _ ha,disjoint_left.mp hd ha⟩

theorem treeOK.large (ht : treeOK key s P (.fork l b)) : 1 < s.card := by
  obtain ⟨_,_,hd,he,_⟩ := tree_fork.mp ht
  exact lt_of_le_of_lt (card_pos.mpr (taxa_ne b))
    (card_lt_card (smaller_left (taxa_ne l) hd he))

theorem one_tip (ht : treeOK key {x} P t) : t = .tip x := by
  cases t with
  | tip a => rw [show a = x by simpa using ht.leaves]
  | fork l b => have := ht.large; simp at this

theorem one_count (key : α → ℕ) (hp : P {x}) : countShapes key {x} P = 1 := by
  change Nat.card (Trees key {x} P) = 1
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun t u => Subtype.ext ((one_tip t.2).trans (one_tip u.2).symm)⟩,⟨⟨_,tip_ok hp⟩⟩⟩

end BackboneDegree
