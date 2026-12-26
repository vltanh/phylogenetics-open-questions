module
public import RankedDistance.Defs
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

theorem uniform.sub (u : uniform C H) (p : A ∈ C) (x : a ∈ A) (e : a ∈ H) : A ⊆ H :=
  fun _ y => u A p a x _ y e

theorem partition.eq (h : partition C) (p : A ∈ C) (q : B ∈ C)
    (i : a ∈ A) (j : a ∈ B) : A = B := by
  by_contra ne
  exact disjoint_left.mp (h A p B q ne) i j

theorem partition.uniform (h : partition C) (p : A ∈ C) : RankedDistance.uniform C A := by
  intro B j a x b y t
  exact h.eq j p x t ▸ y

theorem mem_merge {U : Cluster n} : U ∈ merge C A B ↔
    U = A ∪ B ∨ (U ≠ B ∧ U ≠ A ∧ U ∈ C) := by
  simp [merge]

theorem merge_full (h : full C) (A B : Cluster n) : full (merge C A B) := by
  intro x
  obtain ⟨U,i,m⟩ := h x
  by_cases a : U = A
  · exact ⟨_,mem_merge.mpr (.inl rfl),mem_union_left _ (a ▸ m)⟩
  by_cases b : U = B
  · exact ⟨_,mem_merge.mpr (.inl rfl),mem_union_right _ (b ▸ m)⟩
  exact ⟨U,mem_merge.mpr (.inr ⟨b,a,i⟩),m⟩

theorem packed.merge (h : packed C) (p : A ∈ C) (q : B ∈ C) :
    packed (RankedDistance.merge C A B) := by
  constructor
  · intro I i J j ne
    rcases mem_merge.mp i with rfl|⟨e,f,g⟩ <;> rcases mem_merge.mp j with rfl|⟨x,y,z⟩
    · exact (ne rfl).elim
    · exact disjoint_union_left.mpr ⟨h.1 _ p _ z y.symm,h.1 _ q _ z x.symm⟩
    · exact disjoint_union_right.mpr ⟨h.1 _ g _ p f,h.1 _ g _ q e⟩
    exact h.1 _ g _ z ne
  intro I i
  rcases mem_merge.mp i with rfl|⟨_,_,g⟩
  · exact (h.2 _ p).mono (subset_union_left)
  exact h.2 _ g

theorem proper.merge (h : proper C) (p : A ∈ C) (q : B ∈ C) :
    proper (RankedDistance.merge C A B) :=
  ⟨h.1.merge p q,merge_full h.2 A B⟩

theorem merge_card (h : packed C) (p : A ∈ C) (q : B ∈ C) (ne : A ≠ B) :
    (merge C A B).card + 1 = C.card := by
  have o : A ∪ B ∉ (C.erase A).erase B := by
    intro m
    obtain ⟨_,l⟩ := mem_erase.mp m
    obtain ⟨a,b⟩ := mem_erase.mp l
    obtain ⟨x,i⟩ := h.2 _ p
    exact a (h.1.eq b p (mem_union_left _ i) i)
  have u := mem_erase.mpr ⟨ne.symm,q⟩
  unfold merge
  rw [card_insert_of_notMem o,card_erase_add_one u,card_erase_add_one p]

theorem uniform_merge (p : A ∈ C) (q : B ∈ C) (u : a ∈ A) (v : b ∈ B) :
    uniform (merge C A B) H ↔ uniform C H ∧ (a ∈ H ↔ b ∈ H) := by
  have t : A ∪ B ∈ merge C A B := mem_insert_self _ _
  constructor
  · intro r
    have z := r _ t
    have l : a ∈ A ∪ B := mem_union_left _ u
    have m : b ∈ A ∪ B := mem_union_right _ v
    refine ⟨?_,z a l b m,z b m a l⟩
    intro I i x j y k
    by_cases e : I = A
    · subst I
      exact z x (mem_union_left _ j) y (mem_union_left _ k)
    by_cases f : I = B
    · subst I
      exact z x (mem_union_right _ j) y (mem_union_right _ k)
    exact r _ (mem_merge.mpr (.inr ⟨f,e,i⟩)) x j y k
  rintro ⟨r,e⟩ I i x j y k s
  rcases mem_merge.mp i with rfl|⟨_,_,g⟩
  · have z : a ∈ H := (mem_union.mp j).elim (fun l => r _ p x l _ u s)
      (fun l => e.mpr (r _ q x l _ v s))
    exact (mem_union.mp k).elim (fun m => r.sub p u z m) (fun m => r.sub q v (e.mp z) m)
  exact r _ g x j y k s

end RankedDistance
