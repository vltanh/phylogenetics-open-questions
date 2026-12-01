import PairDisentangling.Defs

namespace PairDisentangling.NodeTree

theorem repr_mem (t : NodeTree) : repr t ∈ labels t := by
  induction t with
  | leaf a => simp [repr, labels]
  | fork l r ih _ => exact Finset.mem_union_left _ ih

theorem root_clade (t : NodeTree) : labels t ∈ clades t := by
  cases t <;> simp [labels, clades]

theorem clade_subset (t : NodeTree) (C : Finset ℕ) (hC : C ∈ clades t) : C ⊆ labels t := by
  induction t with
  | leaf a =>
      have he : C = {a} := by simpa [clades] using hC
      subst C
      exact Finset.Subset.refl _
  | fork l r ihl ihr =>
      simp only [clades, Finset.mem_insert, Finset.mem_union] at hC
      rcases hC with rfl | h | h
      · exact Finset.Subset.refl _
      · exact (ihl h).trans (Finset.subset_union_left)
      · exact (ihr h).trans (Finset.subset_union_right)

theorem repr_le (t : NodeTree) (ht : Canonical t) (a : ℕ) (ha : a ∈ labels t) : repr t ≤ a := by
  induction t with
  | leaf b =>
      have he : a = b := by simpa [labels] using ha
      subst a
      exact le_refl _
  | fork l r ihl ihr =>
      rcases ht with ⟨hl, hr, hlt, _⟩
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ihl hl ha
      · exact le_trans (Nat.le_of_lt hlt) (ihr hr ha)

theorem no_triple_across (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b c : ℕ) (ha : a ∈ labels l) (hb : b ∈ labels r)
    (hc : c ∈ labels (.fork l r)) : ¬ Triple (.fork l r) a b c := by
  rintro ⟨C, hC, haC, hbC, hcC⟩
  simp only [clades, Finset.mem_insert, Finset.mem_union] at hC
  rcases hC with rfl | h | h
  · exact hcC hc
  · exact Finset.disjoint_left.mp hd (clade_subset l C h hbC) hb
  · exact Finset.disjoint_left.mp hd ha (clade_subset r C h haC)

theorem triple_swap (t : NodeTree) (a b c : ℕ) : Triple t a b c ↔ Triple t b a c := by
  unfold Triple
  aesop

theorem triple_left (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b c : ℕ) (ha : a ∈ labels l) (hb : b ∈ labels l) (hc : c ∈ labels r) :
    Triple (.fork l r) a b c := by
  refine ⟨labels l, ?_, ha, hb, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (root_clade l))
  · exact fun h => Finset.disjoint_left.mp hd h hc

theorem triple_right (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b c : ℕ) (ha : a ∈ labels r) (hb : b ∈ labels r) (hc : c ∈ labels l) :
    Triple (.fork l r) a b c := by
  refine ⟨labels r, ?_, ha, hb, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (root_clade r))
  · exact fun h => Finset.disjoint_left.mp hd hc h

theorem triple_inside_left (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b c : ℕ) (ha : a ∈ labels l) (hc : c ∈ labels l) :
    Triple (.fork l r) a b c ↔ Triple l a b c := by
  constructor
  · rintro ⟨C, hC, haC, hbC, hcC⟩
    simp only [clades, Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | h | h
    · exact False.elim (hcC (Finset.mem_union_left _ hc))
    · exact ⟨C, h, haC, hbC, hcC⟩
    · exact False.elim (Finset.disjoint_left.mp hd ha (clade_subset r C h haC))
  · rintro ⟨C, hC, haC, hbC, hcC⟩
    exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_union_left _ hC), haC, hbC, hcC⟩

theorem triple_inside_right (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b c : ℕ) (ha : a ∈ labels r) (hc : c ∈ labels r) :
    Triple (.fork l r) a b c ↔ Triple r a b c := by
  constructor
  · rintro ⟨C, hC, haC, hbC, hcC⟩
    simp only [clades, Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | h | h
    · exact False.elim (hcC (Finset.mem_union_right _ hc))
    · exact False.elim (Finset.disjoint_left.mp hd (clade_subset l C h haC) ha)
    · exact ⟨C, h, haC, hbC, hcC⟩
  · rintro ⟨C, hC, haC, hbC, hcC⟩
    exact ⟨C, Finset.mem_insert_of_mem (Finset.mem_union_right _ hC), haC, hbC, hcC⟩

theorem answer_left (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b z : ℕ) (ha : a ∈ labels l) (hb : b ∈ labels r) (hz : z ∈ labels l) :
    answer (.fork l r) a b z = .left := by
  simp only [answer, if_pos (triple_left l r hd a z b ha hz hb)]

theorem answer_right (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b z : ℕ) (ha : a ∈ labels l) (hb : b ∈ labels r) (hz : z ∈ labels r) :
    answer (.fork l r) a b z = .right := by
  have hn := no_triple_across l r hd a z b ha hz (Finset.mem_union_right _ hb)
  simp only [answer, if_neg hn, if_pos (triple_right l r hd b z a hb hz ha)]

theorem answer_above_right (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b z : ℕ) (ha : a ∈ labels l) (hb : b ∈ labels l) (hz : z ∈ labels r) :
    answer (.fork l r) a b z = .above := by
  have h₁ := no_triple_across l r hd a z b ha hz (Finset.mem_union_left _ hb)
  have h₂ := no_triple_across l r hd b z a hb hz (Finset.mem_union_left _ ha)
  simp only [answer, if_neg h₁, if_neg h₂]

theorem answer_inside_left (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b z : ℕ) (ha : a ∈ labels l) (hb : b ∈ labels l) :
    answer (.fork l r) a b z = answer l a b z := by
  classical
  unfold answer
  refine ite_congr (propext (triple_inside_left l r hd a z b ha hb)) (fun _ => rfl) ?_
  intro _
  exact ite_congr (propext (triple_inside_left l r hd b z a hb ha))
    (fun _ => rfl) (fun _ => rfl)

theorem answer_inside_right (l r : NodeTree) (hd : Disjoint (labels l) (labels r))
    (a b z : ℕ) (ha : a ∈ labels r) (hb : b ∈ labels r) :
    answer (.fork l r) a b z = answer r a b z := by
  classical
  unfold answer
  refine ite_congr (propext (triple_inside_right l r hd a z b ha hb)) (fun _ => rfl) ?_
  intro _
  exact ite_congr (propext (triple_inside_right l r hd b z a hb ha))
    (fun _ => rfl) (fun _ => rfl)

theorem erase_absent (t : NodeTree) (z : ℕ) (hz : z ∉ labels t) : erase z t = some t := by
  induction t with
  | leaf a => simp_all [erase, labels, eq_comm]
  | fork l r ihl ihr =>
      have hl : z ∉ labels l := fun h => hz (Finset.mem_union_left _ h)
      have hr : z ∉ labels r := fun h => hz (Finset.mem_union_right _ h)
      simp only [erase, ihl hl, ihr hr]

theorem erase_none (t : NodeTree) (ht : Canonical t) (z : ℕ)
    (he : erase z t = none) : t = .leaf z := by
  induction t with
  | leaf a =>
      by_cases h : a = z
      · subst a; rfl
      · simp [erase, h] at he
  | fork l r ihl ihr =>
      rcases ht with ⟨hl, hr, hlt, hd⟩
      cases hel : erase z l with
      | some u => cases her : erase z r <;> simp [erase, hel, her] at he
      | none =>
          cases her : erase z r with
          | some v => simp [erase, hel, her] at he
          | none =>
              have el := ihl hl hel
              have er := ihr hr her
              subst l; subst r
              simp [repr] at hlt

theorem erase_subset (t : NodeTree) (z : ℕ) (u : NodeTree)
    (he : erase z t = some u) : labels u ⊆ labels t := by
  induction t generalizing u with
  | leaf a =>
      by_cases h : a = z
      · simp [erase, h] at he
      · have hu : u = .leaf a := by simpa [erase, h, eq_comm] using he
        subst u; exact Finset.Subset.refl _
  | fork l r ihl ihr =>
      cases hel : erase z l with
      | none =>
          cases her : erase z r with
          | none => simp [erase, hel, her] at he
          | some v =>
              have hu : u = v := by simpa [erase, hel, her, eq_comm] using he
              subst u
              exact (ihr v her).trans Finset.subset_union_right
      | some v =>
          cases her : erase z r with
          | none =>
              have hu : u = v := by simpa [erase, hel, her, eq_comm] using he
              subst u
              exact (ihl v hel).trans Finset.subset_union_left
          | some w =>
              have hu : u = .fork v w := by simpa [erase, hel, her, eq_comm] using he
              subst u
              exact Finset.union_subset_union (ihl v hel) (ihr w her)

theorem insert_query_congr (t : NodeTree) (z : ℕ) (q q' : ℕ → ℕ → ℕ → Direction)
    (he : ∀ a ∈ labels t, ∀ b ∈ labels t, q a b z = q' a b z) :
    insertLeaf z q t = insertLeaf z q' t := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr =>
      have hroot := he (repr l) (Finset.mem_union_left _ (repr_mem l))
        (repr r) (Finset.mem_union_right _ (repr_mem r))
      have hl : insertLeaf z q l = insertLeaf z q' l :=
        ihl (fun a ha b hb => he a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))
      have hr : insertLeaf z q r = insertLeaf z q' r :=
        ihr (fun a ha b hb => he a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))
      simp only [insertLeaf, hroot, hl, hr]

theorem insert_above (t : NodeTree) (z : ℕ) (q : ℕ → ℕ → ℕ → Direction)
    (hq : ∀ a ∈ labels t, ∀ b ∈ labels t, q a b z = .above) :
    insertLeaf z q t = .fork t (.leaf z) := by
  cases t with
  | leaf a => rfl
  | fork l r =>
      simp only [insertLeaf, hq (repr l) (Finset.mem_union_left _ (repr_mem l))
        (repr r) (Finset.mem_union_right _ (repr_mem r))]

/-- Actual tree insertion correctness, not a trace-certificate assumption.
The freshly inserted taxon is the largest label, as in the implementation. -/
theorem insert_erase_largest (t : NodeTree) (ht : Canonical t) (z : ℕ)
    (hz : z ∈ labels t) (hmax : ∀ a ∈ labels t, a ≤ z)
    (u : NodeTree) (he : erase z t = some u) : insertLeaf z (answer t) u = t := by
  induction t generalizing u with
  | leaf a =>
      have ha : a = z := by simpa [labels, eq_comm] using hz
      simp [erase, ha] at he
  | fork l r ihl ihr =>
      rcases ht with ⟨hl, hr, hlt, hd⟩
      rcases Finset.mem_union.mp hz with hz | hz
      · have hzr : z ∉ labels r := fun h => Finset.disjoint_left.mp hd hz h
        have her := erase_absent r z hzr
        cases hel : erase z l with
        | none =>
            have el := erase_none l hl z hel
            have hb := hmax (repr r) (Finset.mem_union_right _ (repr_mem r))
            rw [el] at hlt
            simp only [repr] at hlt
            omega
        | some v =>
            have hu : u = .fork v r := by simpa [erase, hel, her, eq_comm] using he
            subst u
            have hva : repr v ∈ labels l := erase_subset l z v hel (repr_mem v)
            have hdir := answer_left l r hd (repr v) (repr r) z hva (repr_mem r) hz
            have ih := ihl hl hz (fun a ha => hmax a (Finset.mem_union_left _ ha)) v hel
            have hq := insert_query_congr v z (answer (.fork l r)) (answer l)
              (fun a ha b hb => answer_inside_left l r hd a b z
                (erase_subset l z v hel ha) (erase_subset l z v hel hb))
            simp only [insertLeaf, hdir, hq, ih]
      · have hzl : z ∉ labels l := fun h => Finset.disjoint_left.mp hd h hz
        have hel := erase_absent l z hzl
        cases her : erase z r with
        | none =>
            have er := erase_none r hr z her
            have hu : u = l := by simpa [erase, hel, her, eq_comm] using he
            subst u
            rw [er]
            apply insert_above
            intro a ha b hb
            exact answer_above_right l (.leaf z) (er ▸ hd) a b z ha hb (by simp [labels])
        | some v =>
            have hu : u = .fork l v := by simpa [erase, hel, her, eq_comm] using he
            subst u
            have hvb : repr v ∈ labels r := erase_subset r z v her (repr_mem v)
            have hdir := answer_right l r hd (repr l) (repr v) z (repr_mem l) hvb hz
            have ih := ihr hr hz (fun a ha => hmax a (Finset.mem_union_right _ ha)) v her
            have hq := insert_query_congr v z (answer (.fork l r)) (answer r)
              (fun a ha b hb => answer_inside_right l r hd a b z
                (erase_subset r z v her ha) (erase_subset r z v her hb))
            simp only [insertLeaf, hdir, hq, ih]

theorem leaf_count_pos (t : NodeTree) : 1 ≤ leafCount t := by
  induction t <;> simp_all [leafCount] <;> omega

theorem insertion_cost_le (t : NodeTree) (z : ℕ) (q : ℕ → ℕ → ℕ → Direction) :
    insertionCost z q t ≤ leafCount t - 1 := by
  induction t with
  | leaf a => simp [insertionCost, leafCount]
  | fork l r ihl ihr =>
      have hl := leaf_count_pos l
      have hr := leaf_count_pos r
      cases h : q (repr l) (repr r) z <;> simp only [insertionCost, h, leafCount] <;> omega

end PairDisentangling.NodeTree
