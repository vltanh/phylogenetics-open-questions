module

public import NearAnchor.Quartets

@[expose] public section
namespace NearAnchor
open Finset
namespace Tree

theorem leafCount_pos (t : Tree) : 0 < t.leafCount := by
  induction t with
  | leaf _ => simp [leafCount]
  | fork l r il ir => simp only [leafCount]; omega

theorem first_mem (t : Tree) : t.first ∈ t.leaves := by
  induction t with
  | leaf x => simp [first,leaves]
  | fork l r il ir =>
    by_cases h : l.first ≤ r.first
    · simp only [first,leaves,min_eq_left h,mem_union]
      exact Or.inl il
    · simp only [first,leaves,min_eq_right (le_of_not_ge h),mem_union]
      exact Or.inr ir

theorem prune_fresh (t : Tree) (x : ℕ) (hx : x ∉ t.leaves) : t.prune x = some t := by
  induction t with
  | leaf a => simp only [leaves,mem_singleton] at hx; simp [prune,Ne.symm hx]
  | fork l r il ir =>
    simp only [leaves,mem_union,not_or] at hx
    simp [prune,il hx.1,ir hx.2]

theorem inserted_leaves (t : Tree) (x : ℕ) {u : Tree} (hu : u ∈ t.insertions x) :
    u.leaves = insert x t.leaves := by
  induction t generalizing u with
  | leaf a =>
    simp only [insertions,List.mem_singleton] at hu
    subst u
    ext y
    simp [leaves,or_comm,or_left_comm,or_assoc]
  | fork l r il ir =>
    simp only [insertions,List.mem_append,List.mem_singleton,List.mem_map] at hu
    rcases hu with (rfl | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩
    · ext y; simp [leaves,or_comm,or_left_comm,or_assoc]
    · simp [leaves,il hv,Finset.insert_union]
    · ext y; simp [leaves,ir hv,or_comm,or_left_comm,or_assoc]

theorem inserted_leafCount (t : Tree) (x : ℕ) {u : Tree} (hu : u ∈ t.insertions x) :
    u.leafCount = t.leafCount + 1 := by
  induction t generalizing u with
  | leaf a =>
    simp only [insertions,List.mem_singleton] at hu
    subst u
    simp [leafCount]
  | fork l r il ir =>
    simp only [insertions,List.mem_append,List.mem_singleton,List.mem_map] at hu
    rcases hu with (rfl | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩
    · simp [leafCount]
    · simp [leafCount,il hv]; omega
    · simp [leafCount,ir hv]; omega

theorem insertion_count (t : Tree) (x : ℕ) :
    (t.insertions x).length = 2*t.leafCount-1 := by
  induction t with
  | leaf a => simp [insertions,leafCount]
  | fork l r il ir =>
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    simp only [insertions,List.length_append,List.length_singleton,List.length_map,
      il,ir,leafCount]
    omega

theorem prune_inserted (t : Tree) (x : ℕ) (hx : x ∉ t.leaves)
    {u : Tree} (hu : u ∈ t.insertions x) : u.prune x = some t := by
  induction t generalizing u with
  | leaf a =>
    simp only [insertions,List.mem_singleton] at hu
    subst u
    simp only [leaves,mem_singleton] at hx
    simp [prune,Ne.symm hx]
  | fork l r il ir =>
    have hl : x ∉ l.leaves := fun h => hx (mem_union_left _ h)
    have hr : x ∉ r.leaves := fun h => hx (mem_union_right _ h)
    simp only [insertions,List.mem_append,List.mem_singleton,List.mem_map] at hu
    rcases hu with (rfl | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩
    · simp [prune,prune_fresh l x hl,prune_fresh r x hr]
    · simp [prune,il hl hv,prune_fresh r x hr]
    · simp [prune,prune_fresh l x hl,ir hr hv]

theorem inserted_legal (t : Tree) (ht : t.Legal) (x : ℕ) (hx : x ∉ t.leaves)
    {u : Tree} (hu : u ∈ t.insertions x) : u.Legal := by
  induction t generalizing u with
  | leaf a =>
    simp only [insertions,List.mem_singleton] at hu
    subst u
    simpa [Legal,leaves,Finset.disjoint_singleton_left,ne_comm] using hx
  | fork l r il ir =>
    have hl : x ∉ l.leaves := fun h => hx (mem_union_left _ h)
    have hr : x ∉ r.leaves := fun h => hx (mem_union_right _ h)
    simp only [insertions,List.mem_append,List.mem_singleton,List.mem_map] at hu
    rcases hu with (rfl | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩
    · exact ⟨ht,trivial,by simpa [leaves,Finset.disjoint_singleton_right] using hx⟩
    · refine ⟨il ht.1 hl hv,ht.2.1,?_⟩
      rw [inserted_leaves l x hv]
      exact Finset.disjoint_insert_left.mpr ⟨hr,ht.2.2⟩
    · refine ⟨ht.1,ir ht.2.1 hr hv,?_⟩
      rw [inserted_leaves r x hv]
      exact Finset.disjoint_insert_right.mpr ⟨hl,ht.2.2⟩

theorem inserted_first (t : Tree) (x : ℕ) (hx : ∀ a ∈ t.leaves, a < x)
    {u : Tree} (hu : u ∈ t.insertions x) : u.first = t.first := by
  induction t generalizing u with
  | leaf a =>
    simp only [insertions,List.mem_singleton] at hu
    subst u
    simp [first,min_eq_left (le_of_lt (hx a (mem_singleton_self a)))]
  | fork l r il ir =>
    simp only [insertions,List.mem_append,List.mem_singleton,List.mem_map] at hu
    rcases hu with (rfl | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩
    · exact min_eq_left (le_of_lt (hx _ (Tree.fork l r).first_mem))
    · simp only [first,il (fun a ha => hx a (mem_union_left _ ha)) hv]
    · simp only [first,ir (fun a ha => hx a (mem_union_right _ ha)) hv]

theorem inserted_canonical (t : Tree) (ht : t.Canonical) (x : ℕ)
    (hx : ∀ a ∈ t.leaves, a < x) {u : Tree} (hu : u ∈ t.insertions x) : u.Canonical := by
  induction t generalizing u with
  | leaf a =>
    simp only [insertions,List.mem_singleton] at hu
    subst u
    exact ⟨trivial,trivial,hx a (mem_singleton_self a)⟩
  | fork l r il ir =>
    have hl := fun a ha => hx a (mem_union_left r.leaves ha)
    have hr := fun a ha => hx a (mem_union_right l.leaves ha)
    simp only [insertions,List.mem_append,List.mem_singleton,List.mem_map] at hu
    rcases hu with (rfl | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩
    · exact ⟨ht,trivial,hx _ (Tree.fork l r).first_mem⟩
    · exact ⟨il ht.1 hl hv,ht.2.1,by rw [inserted_first l x hl hv]; exact ht.2.2⟩
    · exact ⟨ht.1,ir ht.2.1 hr hv,by rw [inserted_first r x hr hv]; exact ht.2.2⟩

/-- Every insertion has a literal fork at the top. -/
theorem inserted_not_leaf (t : Tree) (x : ℕ) {u : Tree} (hu : u ∈ t.insertions x)
    (a : ℕ) : u ≠ .leaf a := by
  induction t with
  | leaf b => simp [insertions] at hu; subst u; simp
  | fork l r il ir =>
    simp only [insertions,List.mem_append,List.mem_singleton,List.mem_map] at hu
    rcases hu with (rfl | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩ <;> simp

/-- Distinct incoming edges produce distinct labelled trees. -/
theorem insertions_nodup (t : Tree) (x : ℕ) (hx : x ∉ t.leaves) :
    (t.insertions x).Nodup := by
  induction t with
  | leaf a => simp [insertions]
  | fork l r il ir =>
    have hl : x ∉ l.leaves := fun h => hx (mem_union_left _ h)
    have hr : x ∉ r.leaves := fun h => hx (mem_union_right _ h)
    have ml : ((l.insertions x).map (fun u => Tree.fork u r)).Nodup :=
      (il hl).map (fun _ _ h => (Tree.fork.inj h).1)
    have mr : ((r.insertions x).map (fun v => Tree.fork l v)).Nodup :=
      (ir hr).map (fun _ _ h => (Tree.fork.inj h).2)
    simp only [insertions,List.nodup_append',List.nodup_singleton,List.disjoint_iff_ne]
    refine ⟨⟨trivial,ml,?_⟩,mr,?_⟩
    · intro a ha b hb eq
      simp only [List.mem_singleton] at ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      subst a
      have h := (Tree.fork.inj eq).2
      have : x ∈ r.leaves := by rw [← h]; simp [leaves]
      exact hr this
    · intro a ha b hb eq
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      simp only [List.mem_append,List.mem_singleton,List.mem_map] at ha
      rcases ha with rfl | ⟨u,hu,rfl⟩
      · exact inserted_not_leaf r x hv x ((Tree.fork.inj eq).2.symm)
      · have heq := (Tree.fork.inj eq).1
        have : x ∈ l.leaves := by
          rw [← heq,inserted_leaves l x hu]
          exact mem_insert_self ..
        exact hl this

/-- Insertion families of different parents are disjoint: deleting the added
leaf recovers the parent, including when that insertion was above the root. -/
theorem insertion_parent_unique (s t : Tree) (x : ℕ)
    (hs : x ∉ s.leaves) (ht : x ∉ t.leaves) {u : Tree}
    (hu : u ∈ s.insertions x) (hv : u ∈ t.insertions x) : s = t := by
  have a := prune_inserted s x hs hu
  have b := prune_inserted t x ht hv
  exact Option.some.inj (a.symm.trans b)

end Tree
end NearAnchor
