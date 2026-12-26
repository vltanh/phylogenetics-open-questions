module
public import AlignmentScores.Defs

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

section
variable {n : ℕ}

lemma some_leaf (t : Tree n) : ∃ x, x ∈ t.leaves := by
  induction t with
  | leaf i => exact ⟨i,by simp [Tree.leaves]⟩
  | fork l r hl _ =>
    obtain ⟨i,hi⟩ := hl
    exact ⟨i,List.mem_append_left _ hi⟩

lemma valid_length {t : Tree n} (h : t.valid) : t.leaves.length = n := by
  have eq : t.leaves.toFinset = univ := by ext i; simp [h.2 i]
  rw [← List.toFinset_card_of_nodup h.1,eq,card_univ,Fintype.card_fin]

lemma edge_length (t : Tree n) : t.edgeClades.length + 2 = 2*t.leaves.length := by
  induction t with
  | leaf => simp [Tree.leaves,Tree.edgeClades]
  | fork _ _ h g =>
    simp only [Tree.leaves,Tree.edgeClades,List.length_append,List.length_cons]
    omega

lemma edge_inside (t : Tree n) (C : Finset (Fin n)) (h : C ∈ t.edgeClades) :
    C.Nonempty ∧ C ⊆ t.leaves.toFinset := by
  induction t with
  | leaf => simp [Tree.edgeClades] at h
  | fork l r hl hr =>
    rw [Tree.leaves,List.toFinset_append]
    simp only [Tree.edgeClades,List.cons_append,List.mem_cons,List.mem_append] at h
    rcases h with rfl|rfl|h|h
    · obtain ⟨i,hi⟩ := some_leaf l
      exact ⟨⟨i,List.mem_toFinset.mpr hi⟩,subset_union_left⟩
    · obtain ⟨i,hi⟩ := some_leaf r
      exact ⟨⟨i,List.mem_toFinset.mpr hi⟩,subset_union_right⟩
    · exact ⟨(hl h).1,(hl h).2.trans subset_union_left⟩
    · exact ⟨(hr h).1,(hr h).2.trans subset_union_right⟩

private lemma branch_in (l r : Tree n) (C : Finset (Fin n)) (h : C ∈ (l.fork r).edgeClades) :
    C ⊆ l.leaves.toFinset ∨ C ⊆ r.leaves.toFinset := by
  simp only [Tree.edgeClades,List.cons_append,List.mem_cons,List.mem_append] at h
  rcases h with rfl|rfl|h|h
  · exact .inl (Subset.refl _)
  · exact .inr (Subset.refl _)
  · exact .inl (edge_inside _ _ h).2
  · exact .inr (edge_inside _ _ h).2

lemma edge_proper (t : Tree n) (nd : t.leaves.Nodup) (C : Finset (Fin n))
    (h : C ∈ t.edgeClades) : ∃ i ∈ t.leaves, i ∉ C := by
  cases t with
  | leaf => simp [Tree.edgeClades] at h
  | fork l r =>
    rw [Tree.leaves] at nd ⊢
    have d := (List.nodup_append'.mp nd).2.2
    rcases branch_in l r C h with a|a
    · obtain ⟨i,hi⟩ := some_leaf r
      exact ⟨i,List.mem_append_right _ hi,fun u =>
        List.disjoint_left.mp d (List.mem_toFinset.mp (a u)) hi⟩
    · obtain ⟨i,hi⟩ := some_leaf l
      exact ⟨i,List.mem_append_left _ hi,fun u =>
        List.disjoint_left.mp d hi (List.mem_toFinset.mp (a u))⟩

private lemma edge_nodup (t : Tree n) (nd : t.leaves.Nodup) : t.edgeClades.Nodup := by
  have own (u : Tree n) (d : u.leaves.Nodup) : u.leaves.toFinset ∉ u.edgeClades := by
    intro h
    obtain ⟨i,hi,miss⟩ := edge_proper u d _ h
    exact miss (List.mem_toFinset.mpr hi)
  induction t with
  | leaf => simp [Tree.edgeClades]
  | fork l r hl hr =>
    obtain ⟨dl,dr,d⟩ := List.nodup_append'.mp nd
    have cross (C) (a : C.Nonempty) (x : C ⊆ l.leaves.toFinset)
        (y : C ⊆ r.leaves.toFinset) : False := by
      obtain ⟨i,hi⟩ := a
      exact List.disjoint_left.mp d (List.mem_toFinset.mp (x hi)) (List.mem_toFinset.mp (y hi))
    have left : l.leaves.toFinset.Nonempty := by
      obtain ⟨i,hi⟩ := some_leaf l
      exact ⟨i,List.mem_toFinset.mpr hi⟩
    simp only [Tree.edgeClades,List.cons_append,List.nodup_cons,List.mem_cons,List.mem_append,
      List.nodup_append',not_or]
    refine ⟨⟨?_,own _ dl,?_⟩,⟨?_,own _ dr⟩,hl dl,hr dr,List.disjoint_left.mpr ?_⟩
    · exact fun eq => cross _ left (Subset.refl _) eq.subset
    · exact fun h => cross _ left (Subset.refl _) (edge_inside _ _ h).2
    · exact fun h => cross _ (edge_inside _ _ h).1 (edge_inside _ _ h).2 (Subset.refl _)
    · intro C a b
      exact cross C (edge_inside _ _ a).1 (edge_inside _ _ a).2 (edge_inside _ _ b).2

private def sides (t : Tree n) :=
  t.edgeClades.toFinset ∪ t.edgeClades.toFinset.image (fun c => univ \ c)

private lemma in_sides (t : Tree n) (C : Finset (Fin n)) : C ∈ sides t ↔ displays t C := by
  have iff (D : Finset (Fin n)) : univ \ D = C ↔ D = univ \ C := by
    constructor
    · intro h; rw [← h]; ext; simp
    · intro h; rw [h]; ext; simp
  simp [sides,displays,iff]

private lemma root_inter (l r : Tree n) (h : (l.fork r).valid) :
    let E := (l.fork r).edgeClades.toFinset
    (E ∩ E.image (fun c => univ \ c)).card = 2 := by
  intro E
  obtain ⟨_,_,d⟩ := List.nodup_append'.mp h.1
  have eq : univ \ l.leaves.toFinset = r.leaves.toFinset := by
    ext i
    have all : i ∈ l.leaves ∨ i ∈ r.leaves := List.mem_append.mp (h.2 i)
    simp only [mem_sdiff,mem_univ,true_and,List.mem_toFinset]
    exact ⟨all.resolve_left,fun hr hl => List.disjoint_left.mp d hl hr⟩
  have eq' : univ \ r.leaves.toFinset = l.leaves.toFinset := by rw [← eq]; ext; simp
  have left : l.leaves.toFinset ∈ E := by simp [E,Tree.edgeClades]
  have right : r.leaves.toFinset ∈ E := by simp [E,Tree.edgeClades]
  have neq : l.leaves.toFinset ≠ r.leaves.toFinset := by
    obtain ⟨i,hi⟩ := some_leaf l
    exact fun bad => List.disjoint_left.mp d hi (List.mem_toFinset.mp (bad ▸ List.mem_toFinset.mpr hi))
  have both : E ∩ E.image (fun c => univ \ c) = {l.leaves.toFinset,r.leaves.toFinset} := by
    apply Subset.antisymm
    · intro C hc
      obtain ⟨mem,z⟩ := mem_inter.mp hc
      obtain ⟨D,hd,rev⟩ := mem_image.mp z
      have cl := branch_in l r C (List.mem_toFinset.mp mem)
      have dl := branch_in l r D (List.mem_toFinset.mp hd)
      have ce : C ⊆ l.leaves.toFinset ∨ C ⊆ r.leaves.toFinset := cl
      have de : r.leaves.toFinset ⊆ C ∨ l.leaves.toFinset ⊆ C := by
        rw [← rev]
        apply dl.imp
        · intro a
          rw [← eq]
          exact fun _ hi => mem_sdiff.mpr ⟨mem_univ _,fun y => (mem_sdiff.mp hi).2 (a y)⟩
        · intro a
          rw [← eq']
          exact fun _ hi => mem_sdiff.mpr ⟨mem_univ _,fun y => (mem_sdiff.mp hi).2 (a y)⟩
      simp only [mem_insert,mem_singleton]
      rcases ce with x|x <;> rcases de with y|y
      · obtain ⟨i,hi⟩ := some_leaf r
        exact (List.disjoint_left.mp d (List.mem_toFinset.mp (x (y (List.mem_toFinset.mpr hi)))) hi).elim
      · exact .inl (Subset.antisymm x y)
      · exact .inr (Subset.antisymm x y)
      · obtain ⟨i,hi⟩ := some_leaf l
        exact (List.disjoint_left.mp d hi (List.mem_toFinset.mp (x (y (List.mem_toFinset.mpr hi))))).elim
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_inter.mpr ⟨left,mem_image.mpr ⟨_,right,eq'⟩⟩,
        mem_inter.mpr ⟨right,mem_image.mpr ⟨_,left,eq⟩⟩⟩
  rw [both]
  simp [neq]

private lemma side_size (t : Tree n) (ht : t.valid) (hn : 2 ≤ n) :
    (sides t).card + 6 = 4*n := by
  have len := valid_length ht
  have count := edge_length t
  cases t with
  | leaf i => simp [Tree.leaves] at len; omega
  | fork l r =>
    have uniq : Function.Injective (fun c : Finset (Fin n) => univ \ c) := by
      intro c d h
      have := congrArg (fun s : Finset (Fin n) => univ \ s) h
      simpa using this
    let E := (l.fork r).edgeClades.toFinset
    have all := card_union_add_card_inter E (E.image (fun c => univ \ c))
    have size : E.card = (l.fork r).edgeClades.length := List.toFinset_card_of_nodup (edge_nodup _ ht.1)
    rw [root_inter _ _ ht,card_image_of_injective E uniq,size] at all
    change (E ∪ E.image (fun c => univ \ c)).card + 6 = 4*n
    omega
end

theorem missing_edge {n : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (hn : 2 ≤ n) (diff : ¬ sameTopology t u) :
    ∃ C ∈ t.edgeClades, ¬ displays u C := by
  by_contra! bad
  have sub : sides t ⊆ sides u := by
    intro C hc
    rcases (in_sides t C).mp hc with h|h
    · exact (in_sides _ _).mpr (bad C h)
    · apply (in_sides _ _).mpr
      rcases bad _ h with x|x
      · exact .inr x
      · exact .inl (by simpa using x)
  have eq := eq_of_subset_of_card_le sub (by
    have := side_size t ht hn
    have := side_size u hu hn
    omega)
  exact diff (fun C => by rw [← in_sides,← in_sides,eq])

end AlignmentScoresProof
