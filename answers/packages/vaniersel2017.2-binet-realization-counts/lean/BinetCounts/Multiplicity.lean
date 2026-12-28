module

public import BinetCounts.TreeDefs
public import BinetCounts.Deletion
public import BinetCounts.Structure
public import BinetCounts.FiniteJoin

@[expose] public section
namespace BinetCounts

open Finset

theorem graft_len (x : ℕ) (t : BTree ℕ) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).frontier.length = t.frontier.length + 1 := by
  induction t generalizing p with
  | leaf a =>
    have he : p = [] := by simpa [BTree.slots] using hp
    simp [he,BTree.frontier,BTree.insertAt]
  | fork l r il ir =>
    cases p with
    | nil => simp [BTree.insertAt,BTree.frontier,Nat.add_assoc]
    | cons b p =>
      cases b with
      | false =>
        simp only [BTree.insertAt,BTree.frontier,List.length_append,
          il p ((left_mem_slots l r p).mp hp)]
        omega
      | true =>
        simp only [BTree.insertAt,BTree.frontier,List.length_append,
          ir p ((right_mem_slots l r p).mp hp)]
        omega

theorem graft_on {n : ℕ} {t : BTree ℕ} (ht : orderedOn n t)
    {p : List Bool} (hp : p ∈ t.slots) : orderedOn (n+1) (t.insertAt n p) := by
  refine ⟨graft_ordered n t ht.1 (fun a => (ht.2.2 a).mp) p hp, ?_, ?_⟩
  · have hn : n ∉ t.frontier.toFinset := by simp [ht.2.2]
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := ((t.insertAt n p).frontier : Multiset ℕ))).mp
    change (t.insertAt n p).frontier.toFinset.card = (t.insertAt n p).frontier.length
    rw [insertAt_frontier n t p hp,card_insert_of_notMem hn,
      List.toFinset_card_of_nodup ht.2.1,graft_len n t p hp]
  · intro a
    rw [smaller_frontier n hp,ht.2.2]
    omega

theorem ungraft_on {n : ℕ} {t : BTree ℕ} (ht : orderedOn (n+2) t) :
    ∃ s p, orderedOn (n+1) s ∧ p ∈ s.slots ∧ s.insertAt (n+1) p = t := by
  have hx := (ht.2.2 (n+1)).mpr (by omega)
  have hm : ∀ a ∈ t.frontier, a ≤ n+1 := fun a ha => Nat.le_of_lt_succ ((ht.2.2 a).mp ha)
  rcases delete_largest (n+1) t ht.1 ht.2.1 hx hm with he | ⟨s,p,hp,hso,hsn,hx',rfl⟩
  · have h := (ht.2.2 0).mpr (by omega)
    simp [he,BTree.frontier] at h
  · refine ⟨s,p,⟨hso,hsn,fun a => ?_⟩,hp,rfl⟩
    have h := ht.2.2 a
    rw [smaller_frontier (n+1) hp] at h
    by_cases ha : a = n+1
    · subst a
      simp [hx']
    · rw [or_iff_right ha] at h
      rw [h]
      omega

theorem ordered_length {n : ℕ} {t : BTree ℕ} (ht : orderedOn n t) :
    t.frontier.length = n := by
  have he : t.frontier.toFinset = range n := by ext a; simp [ht.2.2]
  rw [← List.toFinset_card_of_nodup ht.2.1,he,card_range]

theorem tree_count (n : ℕ) :
    Counted (orderedOn (n+1)) (treeMultiplicity n) := by
  induction n with
  | zero =>
    refine ⟨{.leaf 0}, by simp [treeMultiplicity], fun t => ?_⟩
    rw [mem_singleton]
    constructor
    · rintro rfl
      simp [orderedOn,BTree.Ordered,BTree.frontier]
    · intro ht
      have h := ordered_length ht
      cases t with
      | leaf a =>
        have ha := (ht.2.2 a).mp (by simp [BTree.frontier])
        rw [show a = 0 by omega]
      | fork l r =>
        simp only [BTree.frontier,List.length_append] at h
        have := frontier_length_positive l
        have := frontier_length_positive r
        omega
  | succ n ih =>
    obtain ⟨s,hs,hmem⟩ := ih
    let choices := fun t : BTree ℕ => t.slots.toFinset.image (t.insertAt (n+1))
    have hf : ∀ t ∈ s, n+1 ∉ t.frontier := fun t ht =>
      fun hx => (lt_irrefl _) ((((hmem t).mp ht).2.2 (n+1)).mp hx)
    have hi : (s : Set (BTree ℕ)).PairwiseDisjoint choices := by
      intro t ht u hu htu
      apply disjoint_left.mpr
      intro v hvt hvu
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hvt
      obtain ⟨q,hq,he⟩ := mem_image.mp hvu
      exact htu (graft_injective (n+1) t u (hf t ht) (hf u hu) p q
        (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq) he.symm).1
    refine ⟨s.biUnion choices,?_,?_⟩
    · rw [card_biUnion hi,treeMultiplicity,← hs,← Nat.nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro t ht
      unfold choices
      rw [card_image_of_injOn,List.toFinset_card_of_nodup (slots_nodup t)]
      · have h := (tree_slots t).2
        rw [ordered_length ((hmem t).mp ht)] at h
        omega
      · intro p hp q hq he
        exact (graft_injective (n+1) t t (hf t ht) (hf t ht) p q
          (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq) he).2
    · intro u
      simp only [choices,mem_biUnion,mem_image,List.mem_toFinset,hmem]
      constructor
      · rintro ⟨s,h,p,hp,rfl⟩
        exact graft_on h hp
      · intro ht
        obtain ⟨s,p,hs,hp,he⟩ := ungraft_on ht
        exact ⟨s,hs,p,hp,he⟩

end BinetCounts
