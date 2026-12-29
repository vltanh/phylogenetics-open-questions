import ReachableNJ.Defs

namespace ReachableNJ

namespace Quartet
variable {α β : Type*}

theorem side_subset [DecidableEq α] (q : Quartet α) (b : Bool) : side q b ⊆ taxa q := by
  intro x hx
  cases b <;> simp only [side, Bool.false_eq_true, if_false, if_true,
    Finset.mem_insert, Finset.mem_singleton] at hx
  all_goals rcases hx with rfl | rfl <;> simp [taxa]

theorem side_map [DecidableEq α] [DecidableEq β]
    (f : α → β) (q : Quartet α) (b : Bool) : side (map f q) b = (side q b).image f := by
  cases b <;> simp [side, map, Function.comp_def]

theorem good_of_map (f : α → β) (q : Quartet α) (h : Good (map f q)) : Good q := by
  intro i j hij
  exact h (congrArg f hij)

theorem separated_of_map [DecidableEq α] [DecidableEq β]
    (f : α → β) (q r : Quartet α) (h : SideSeparated (map f q) (map f r)) :
    SideSeparated q r := by
  obtain ⟨b, c, hd⟩ := h
  rw [side_map, side_map] at hd
  refine ⟨b, c, Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  exact (Finset.disjoint_left.mp hd) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    (Finset.mem_image.mpr ⟨x, hy, rfl⟩)

end Quartet

namespace Tree
variable {α β : Type*}

theorem leaves_map [DecidableEq α] [DecidableEq β] (f : α → β) (t : Tree α) :
    leaves (map f t) = (leaves t).image f := by
  induction t with
  | leaf x => simp [map, leaves]
  | node l r ihl ihr => simp [map, leaves, ihl, ihr, Finset.image_union]

theorem image_mem_iff [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (S : Finset α) (x : α) :
    f x ∈ S.image f ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
    simpa [hf heq] using hy
  · intro hx; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

theorem image_disjoint_iff [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (S T : Finset α) :
    Disjoint (S.image f) (T.image f) ↔ Disjoint S T := by
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.disjoint_left.mp h) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        (Finset.mem_image.mpr ⟨x, hy, rfl⟩)
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hy
    have hab : a = b := hf (hax.trans hbx.symm)
    subst b
    exact (Finset.disjoint_left.mp h) ha hb

theorem wellFormed_map_iff [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (t : Tree α) :
    WellFormed (map f t) ↔ WellFormed t := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
    simp only [map, WellFormed, leaves_map, ihl, ihr, image_disjoint_iff f hf]

theorem separates_image_iff [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (S : Finset α) (q : Quartet α) :
    Separates (S.image f) (Quartet.map f q) ↔ Separates S q := by
  simp only [Separates, Quartet.map, Function.comp_apply, image_mem_iff f hf]

theorem displays_map_iff [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (t : Tree α) (q : Quartet α) :
    Displays (map f t) (Quartet.map f q) ↔ Displays t q := by
  induction t with
  | leaf x =>
    change Separates (({x} : Finset α).image f) (Quartet.map f q) ↔ _
    exact separates_image_iff f hf _ q
  | node l r ihl ihr =>
    change (Separates (leaves (map f (node l r))) (Quartet.map f q) ∨
      Displays (map f l) (Quartet.map f q) ∨ Displays (map f r) (Quartet.map f q)) ↔ _
    rw [leaves_map, separates_image_iff f hf, ihl, ihr]
    rfl

theorem leaves_extend [DecidableEq α] (xs : List α) (t : Tree α) :
    leaves (extend xs t) = xs.toFinset ∪ leaves t := by
  induction xs with
  | nil => simp [extend]
  | cons x xs ih => simp [extend, leaves, show leaves (List.foldr (fun x u => (leaf x).node u) t xs) = _ from ih, Finset.union_assoc]

theorem displays_extend [DecidableEq α] (xs : List α) (t : Tree α) (q : Quartet α)
    (h : Displays t q) : Displays (extend xs t) q := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact Or.inr (Or.inr ih)

theorem wellFormed_extend [DecidableEq α] (xs : List α) (t : Tree α)
    (hn : xs.Nodup) (ht : WellFormed t) (hd : Disjoint xs.toFinset (leaves t)) :
    WellFormed (extend xs t) := by
  revert hn hd
  induction xs with
  | nil => intro hn hd; exact ht
  | cons x xs ih =>
    intro hn hd
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    have hxt : x ∉ leaves t := by
      intro hx
      exact (Finset.disjoint_left.mp hd) (by simp) hx
    have hdt : Disjoint xs.toFinset (leaves t) := by
      apply Finset.disjoint_left.mpr
      intro y hy hyt
      exact (Finset.disjoint_left.mp hd) (by
        simp only [List.toFinset_cons]
        exact Finset.mem_insert_of_mem hy) hyt
    refine ⟨trivial, ih hnodup hdt, ?_⟩
    apply Finset.disjoint_left.mpr
    intro y hy hyrest
    have hyx : y = x := by simpa [leaves] using hy
    subst y
    change x ∈ leaves (extend xs t) at hyrest
    rw [leaves_extend] at hyrest
    rcases Finset.mem_union.mp hyrest with hxs | htree
    · exact hnot (by simpa using hxs)
    · exact hxt htree

theorem extend_to [DecidableEq α] (t : Tree α) (ht : WellFormed t)
    (U : Finset α) (hs : leaves t ⊆ U) :
    ∃ u, WellFormed u ∧ leaves u = U ∧ ∀ q, Displays t q → Displays u q := by
  let R := U \ leaves t
  have hd : Disjoint R (leaves t) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxt
    exact (Finset.mem_sdiff.mp hx).2 hxt
  refine ⟨extend R.toList t, wellFormed_extend _ _ (Finset.nodup_toList _) ht
    (by simpa using hd), ?_, fun q hq => displays_extend _ _ q hq⟩
  rw [leaves_extend]
  simp only [Finset.toList_toFinset]
  exact Finset.sdiff_union_of_subset hs

theorem side_separates [DecidableEq α] (q : Quartet α) (hq : Quartet.Good q) (b : Bool) :
    Separates (Quartet.side q b) q := by
  have hne : ∀ i j : Fin 4, i ≠ j → q i ≠ q j := fun i j hij heq => hij (hq heq)
  cases b
  · apply Or.inl
    simp [Quartet.side, hne 0 1 (by decide), hne 2 0 (by decide),
      hne 2 1 (by decide), hne 3 0 (by decide), hne 3 1 (by decide)]
  · apply Or.inr
    simp [Quartet.side, hne 2 3 (by decide), hne 0 2 (by decide),
      hne 0 3 (by decide), hne 1 2 (by decide), hne 1 3 (by decide)]

theorem cherry_leaves [DecidableEq α] (q : Quartet α) (b : Bool) :
    leaves (cherry q b) = Quartet.side q b := by
  cases b <;> simp [cherry, leaves, Quartet.side]

theorem cherry_good [DecidableEq α] (q : Quartet α) (hq : Quartet.Good q) (b : Bool) :
    WellFormed (cherry q b) := by
  have h01 : q 0 ≠ q 1 := fun h => (by norm_num : (0 : Fin 4) ≠ 1) (hq h)
  have h23 : q 2 ≠ q 3 := fun h => (by norm_num : (2 : Fin 4) ≠ 3) (hq h)
  cases b <;> simp [cherry, WellFormed, leaves, h01, h23]

theorem cherry_displays [DecidableEq α] (q : Quartet α) (hq : Quartet.Good q) (b : Bool) :
    Displays (cherry q b) q := by
  have h := side_separates q hq b
  cases b <;> exact Or.inl (by simpa [cherry, leaves, Quartet.side] using h)

theorem pairwise_tree [DecidableEq α] (q r : Quartet α)
    (hq : Quartet.Good q) (hr : Quartet.Good r) (hsep : Quartet.SideSeparated q r) :
    ∃ t : Tree α, WellFormed t ∧ leaves t = Quartet.taxa q ∪ Quartet.taxa r ∧
      Displays t q ∧ Displays t r := by
  obtain ⟨b, c, hd⟩ := hsep
  let t := node (cherry q b) (cherry r c)
  have ht : WellFormed t :=
    ⟨cherry_good q hq b, cherry_good r hr c, by simpa only [cherry_leaves] using hd⟩
  have hs : leaves t ⊆ Quartet.taxa q ∪ Quartet.taxa r := by
    intro x hx
    rcases Finset.mem_union.mp hx with hq' | hr'
    · exact Finset.mem_union_left _ (Quartet.side_subset q b (by simpa only [cherry_leaves] using hq'))
    · exact Finset.mem_union_right _ (Quartet.side_subset r c (by simpa only [cherry_leaves] using hr'))
  obtain ⟨u, hu, hleaves, hdis⟩ := extend_to t ht _ hs
  refine ⟨u, hu, hleaves, hdis q ?_, hdis r ?_⟩
  · exact Or.inr (Or.inl (cherry_displays q hq b))
  · exact Or.inr (Or.inr (cherry_displays r hr c))

end Tree

theorem liftTaxon_injective {α : Type*} : Function.Injective (@liftTaxon α) := by
  intro x y h
  exact congrArg Prod.fst h

theorem profileTaxa_map {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    (Q : ι → Quartet α) (f : α → β) :
    profileTaxa (fun i => Quartet.map f (Q i)) = (profileTaxa Q).image f := by
  simp [profileTaxa, Quartet.map, Finset.image_image, Function.comp_def]

theorem relift_tree {α : Type*} [DecidableEq α] (t : Tree (α × Option ℕ))
    (h : ∀ x ∈ t.leaves, x.2 = none) : Tree.map liftTaxon (Tree.map Prod.fst t) = t := by
  induction t with
  | leaf x =>
    have hx := h x (by simp [Tree.leaves])
    rcases x with ⟨a, b⟩
    simp only [Prod.snd] at hx
    subst b
    rfl
  | node l r ihl ihr =>
    have hl : ∀ x ∈ l.leaves, x.2 = none := fun x hx => h x (Finset.mem_union_left _ hx)
    have hr : ∀ x ∈ r.leaves, x.2 = none := fun x hx => h x (Finset.mem_union_right _ hx)
    simp only [Tree.map, ihl hl, ihr hr]

theorem compatible_lift_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    (Q : ι → Quartet α) :
    Compatible (fun i => Quartet.map liftTaxon (Q i)) ↔ Compatible Q := by
  constructor
  · rintro ⟨t, ht, htaxa, hd⟩
    have honly : ∀ x ∈ t.leaves, x.2 = none := by
      intro x hx
      rw [htaxa, profileTaxa_map] at hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      rfl
    have hrelift := relift_tree t honly
    refine ⟨Tree.map Prod.fst t, ?_, ?_, ?_⟩
    · apply (Tree.wellFormed_map_iff liftTaxon liftTaxon_injective _).mp
      simpa only [hrelift] using ht
    · rw [Tree.leaves_map, htaxa, profileTaxa_map, Finset.image_image]
      simp [liftTaxon, Function.comp_def]
    · intro i
      apply (Tree.displays_map_iff liftTaxon liftTaxon_injective _ (Q i)).mp
      simpa only [hrelift] using hd i
  · rintro ⟨t, ht, htaxa, hd⟩
    refine ⟨Tree.map liftTaxon t,
      (Tree.wellFormed_map_iff liftTaxon liftTaxon_injective _).mpr ht, ?_, ?_⟩
    · rw [Tree.leaves_map, htaxa, profileTaxa_map]
    · intro i
      exact (Tree.displays_map_iff liftTaxon liftTaxon_injective _ (Q i)).mpr (hd i)

end ReachableNJ
