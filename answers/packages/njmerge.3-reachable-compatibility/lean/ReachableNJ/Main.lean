module

public import ReachableNJ.Schedule
public import ReachableNJ.Occurrences

@[expose] public section

namespace ReachableNJ

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]

theorem displayed_side (t : Tree α) (q : Quartet α) (h : t.Displays q) :
    (q 0 ∈ t.leaves ∧ q 1 ∈ t.leaves) ∨ (q 2 ∈ t.leaves ∧ q 3 ∈ t.leaves) := by
  induction t with
  | leaf x =>
    change Tree.Separates (Tree.leaves (.leaf x)) q at h
    unfold Tree.Separates at h
    tauto
  | node l r il ir =>
    rcases h with h | h | h
    · unfold Tree.Separates at h
      tauto
    · specialize il h
      simp only [Tree.leaves, Finset.mem_union]
      tauto
    · specialize ir h
      simp only [Tree.leaves, Finset.mem_union]
      tauto

theorem display_required (t : Tree α) (q : Quartet α) (h : t.Displays q) :
    Required t.leaves q ∨ Tree.Separates t.leaves q := by
  have hp := displayed_side t q h
  unfold Required Tree.Separates
  tauto

theorem required_parent {A B : Finset α} {q : Quartet α}
    (h : Required A q) (hd : Disjoint A B) :
    Required (A ∪ B) q ∧ ¬Tree.Separates (A ∪ B) q ∧ ¬Required B q ∧ ¬Tree.Separates B q := by
  have h0 := @Finset.disjoint_left.mp hd (q 0)
  have h1 := @Finset.disjoint_left.mp hd (q 1)
  have h2 := @Finset.disjoint_left.mp hd (q 2)
  have h3 := @Finset.disjoint_left.mp hd (q 3)
  simp only [Required, Tree.Separates, Finset.mem_union] at *
  tauto

theorem leaves_nonempty (t : Tree α) : t.leaves.Nonempty := by
  induction t with
  | leaf i => simp [Tree.leaves]
  | node l r il _ => exact il.mono Finset.subset_union_left

theorem displays_separation (t : Tree α) (q : Quartet α) (h : Tree.Separates t.leaves q) :
    t.Displays q := by
  cases t with
  | leaf i => exact h
  | node l r => exact Or.inl h

theorem feasible_singleton (Q : ι → Quartet α) (h : ∀ i, Quartet.Good (Q i)) (x : α) :
    Feasible Q {x} := by
  refine ⟨.leaf x, trivial, rfl, ?_⟩
  intro i hi
  simp only [Required, Finset.mem_singleton] at hi
  rcases hi with ⟨ha,hb,_⟩ | ⟨ha,hb,_⟩
  · exact False.elim ((by decide : (0 : Fin 4) ≠ 1) (h i (ha.trans hb.symm)))
  · exact False.elim ((by decide : (2 : Fin 4) ≠ 3) (h i (ha.trans hb.symm)))

theorem feasible_split (Q : ι → Quartet α) (S : Finset α) (hs : 2 ≤ S.card) :
    Feasible Q S ↔ ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = S ∧ SplitOK Q A B ∧ Feasible Q A ∧ Feasible Q B := by
  constructor
  · rintro ⟨t, ht, rfl, hd⟩
    cases t with
    | leaf x => simp [Tree.leaves] at hs
    | node l r =>
      refine ⟨l.leaves, r.leaves, leaves_nonempty l, leaves_nonempty r, ht.2.2,
        rfl, ?_, ⟨l,ht.1,rfl,?_⟩, ⟨r,ht.2.1,rfl,?_⟩⟩
      · intro i hi
        rcases hd i hi with h | h | h
        · change Tree.Separates (l.leaves ∪ r.leaves) _ at h
          unfold Tree.Separates at h
          unfold Required at hi
          tauto
        · have := display_required _ _ h
          tauto
        · have := display_required _ _ h
          tauto
      · intro i hi
        obtain ⟨hp,hn,hb,hb'⟩ := required_parent hi ht.2.2
        rcases hd i hp with h | h | h
        · exact False.elim (hn h)
        · exact h
        · exact False.elim ((display_required _ _ h).elim hb hb')
      · intro i hi
        obtain ⟨hp,hn,ha,ha'⟩ := required_parent hi ht.2.2.symm
        rw [Finset.union_comm] at hp hn
        rcases hd i hp with h | h | h
        · exact False.elim (hn h)
        · exact False.elim ((display_required _ _ h).elim ha ha')
        · exact h
  · rintro ⟨A, B, _, _, hd, rfl, hok, ⟨l,hl,rfl,dl⟩, ⟨r,hr,rfl,dr⟩⟩
    refine ⟨.node l r, ⟨hl,hr,hd⟩, rfl, ?_⟩
    intro i hi
    rcases hok i hi with h | h | h | h
    · exact Or.inr (Or.inl (dl i h))
    · exact Or.inr (Or.inr (dr i h))
    · exact Or.inr (Or.inl (displays_separation l _ h))
    · exact Or.inr (Or.inr (displays_separation r _ h))

theorem compatible_feasible [Fintype ι] (Q : ι → Quartet α) :
    Compatible Q ↔ Feasible Q (profileTaxa Q) := by
  constructor
  · rintro ⟨t,ht,he,h⟩
    exact ⟨t,ht,he,fun i _ => h i⟩
  · rintro ⟨t,ht,he,h⟩
    refine ⟨t,ht,he,fun i => h i ?_⟩
    have hm (j : Fin 4) : Q i j ∈ profileTaxa Q :=
      Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
    exact Or.inl ⟨hm 0, hm 1, Or.inl (hm 2)⟩

def fiberSet (U : Finset α) (f : α → β) (B : Finset β) := U.filter fun x => f x ∈ B

omit [DecidableEq α] in
theorem fiber_mem {U : Finset α} {f : α → β} {B : Finset β} {x : α} (hx : x ∈ U) :
    x ∈ fiberSet U f B ↔ f x ∈ B := by
  simp [fiberSet, hx]

omit [DecidableEq α] in
theorem fiber_nonempty (U : Finset α) (f : α → β) (t : Tree β) (q : Quartet α)
    (hu : ∀ j, q j ∈ U) (hd : t.Displays (Quartet.map f q)) :
    (fiberSet U f t.leaves).Nonempty := by
  rcases displayed_side _ _ hd with h | h
  · exact ⟨q 0, (fiber_mem (hu 0)).mpr h.1⟩
  · exact ⟨q 2, (fiber_mem (hu 2)).mpr h.1⟩

theorem fiber_separates (U : Finset α) (f : α → β) (B : Finset β) (q : Quartet α)
    (hu : ∀ j, q j ∈ U) (h : Tree.Separates B (Quartet.map f q)) :
    Tree.Separates (fiberSet U f B) q := by
  simpa only [Tree.Separates, Quartet.map, Function.comp_apply, fiber_mem (hu 0),
    fiber_mem (hu 1), fiber_mem (hu 2), fiber_mem (hu 3)] using h

/-- Replace each leaf by a binary tree of its copies, discarding empty fibers. -/
theorem tree_pullback (U : Finset α) (f : α → β) (t : Tree β) (ht : t.WellFormed)
    (hn : (fiberSet U f t.leaves).Nonempty) :
    ∃ w : Tree α, w.WellFormed ∧ w.leaves = fiberSet U f t.leaves ∧
      ∀ q : Quartet α, (∀ j, q j ∈ U) → t.Displays (Quartet.map f q) → w.Displays q := by
  induction t with
  | leaf y =>
    obtain ⟨x, hx⟩ := hn
    obtain ⟨w, hw, he, _⟩ := Tree.extend_to (.leaf x) trivial _
      (show Tree.leaves (.leaf x) ⊆ _ from Finset.singleton_subset_iff.mpr hx)
    refine ⟨w, hw, he, fun q hq hd => displays_separation _ _ ?_⟩
    rw [he]
    exact fiber_separates U f _ _ hq hd
  | node l r il ir =>
    let A := fiberSet U f l.leaves
    let B := fiberSet U f r.leaves
    have hu : fiberSet U f (Tree.node l r).leaves = A ∪ B := by
      ext x
      simp only [A, B, fiberSet, Finset.mem_filter, Tree.leaves, Finset.mem_union]
      tauto
    have hd : Disjoint A B := by
      exact Finset.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp ht.2.2
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hex : ∃ w : Tree α, w.WellFormed ∧ w.leaves = A ∪ B ∧
        ∀ q : Quartet α, (∀ j, q j ∈ U) →
          (l.Displays (Quartet.map f q) ∨ r.Displays (Quartet.map f q)) → w.Displays q := by
      rw [hu] at hn
      by_cases ha : A.Nonempty
      · obtain ⟨u, hw, he, hdisp⟩ := il ht.1 ha
        by_cases hb : B.Nonempty
        · obtain ⟨v, hw', he', hdisp'⟩ := ir ht.2.1 hb
          refine ⟨.node u v, ⟨hw,hw',by rw [he,he']; exact hd⟩,
            by rw [Tree.leaves,he,he'], fun q hq h => Or.inr ?_⟩
          exact h.imp (hdisp q hq) (hdisp' q hq)
        · refine ⟨u, hw, ?_, fun q hq h => h.elim (hdisp q hq) ?_⟩
          · rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.union_empty]
            exact he
          · exact fun h' => False.elim (hb (fiber_nonempty U f r q hq h'))
      · rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.empty_union] at hn ⊢
        obtain ⟨v, hw, he, hdisp⟩ := ir ht.2.1 hn
        exact ⟨v, hw, he, fun q hq h => h.elim
          (fun h' => False.elim (ha (fiber_nonempty U f l q hq h'))) (hdisp q hq)⟩
    obtain ⟨w, hw, he, hdw⟩ := hex
    have heq := he.trans hu.symm
    refine ⟨w, hw, heq, ?_⟩
    intro q hq h
    rcases h with h | h
    · apply displays_separation
      rw [heq]
      exact fiber_separates U f _ _ hq h
    · exact hdw q hq h

theorem pullback_full (U : Finset α) (f : α → β) (t : Tree β) (ht : t.WellFormed)
    (hn : U.Nonempty) (hm : ∀ x ∈ U, f x ∈ t.leaves) :
    ∃ w : Tree α, w.WellFormed ∧ w.leaves = U ∧
      ∀ q : Quartet α, (∀ j, q j ∈ U) → t.Displays (Quartet.map f q) → w.Displays q := by
  have hu : fiberSet U f t.leaves = U := Finset.filter_true_of_mem hm
  simpa only [hu] using tree_pullback U f t ht (hu.symm ▸ hn)

theorem compatible_preimage [Fintype ι] (Q : ι → Quartet α) (f : α → β)
    (h : Compatible (fun i => Quartet.map f (Q i))) : Compatible Q := by
  obtain ⟨t, ht, he, hd⟩ := h
  rw [profileTaxa_map] at he
  have hn : (profileTaxa Q).Nonempty := by
    have hh := leaves_nonempty t
    rw [he, Finset.image_nonempty] at hh
    exact hh
  obtain ⟨w, hw, he', h'⟩ := pullback_full (profileTaxa Q) f t ht hn
    (fun x hx => he.symm ▸ Finset.mem_image_of_mem f hx)
  exact ⟨w,hw,he',fun i => h' (Q i)
    (fun j => Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩) (hd i)⟩

theorem compatible_prefix {m : ℕ} (taxon : ℕ → α) (s : ℕ)
    (h : Compatible (sourceProfile (m := m) taxon)) :
    Compatible (currentProfile (m := m) taxon s) := by
  exact compatible_preimage _ Prod.fst h

theorem first_rejection {m : ℕ} (taxon : ℕ → α)
    (hi : Compatible (currentProfile (m := m) taxon 0))
    (h : ¬Compatible (sourceProfile (m := m) taxon)) :
    ∃ p < 4 * m, ¬FirstOccurrence taxon p ∧
      (∀ s ≤ p, Compatible (currentProfile (m := m) taxon s)) ∧
      ¬Compatible (currentProfile (m := m) taxon (p+1)) := by
  classical
  have hf : ¬Compatible (currentProfile (m := m) taxon (4*m)) :=
    mt (terminal_compatibility_iff taxon).mp h
  have hex : ∃ s, ¬Compatible (currentProfile (m := m) taxon s) := ⟨_,hf⟩
  have hx := Nat.find_spec hex
  have hn := Nat.find_min' hex hf
  have hh (s : ℕ) (hs : s < Nat.find hex) := Nat.find_min hex hs
  cases e : Nat.find hex with
  | zero => rw [e] at hx; exact False.elim (hx hi)
  | succ p =>
    rw [e] at hn hx hh
    have hpre (s) (hs : s ≤ p) : Compatible (currentProfile (m := m) taxon s) :=
      not_not.mp (hh s (by omega : s < p+1))
    refine ⟨p, by omega, ?_, hpre, hx⟩
    intro hp
    apply hx
    unfold currentProfile
    rw [first_step_unchanged taxon p hp]
    exact hpre p le_rfl

theorem initial_compatible {m : ℕ} (taxon : ℕ → α) (hm : 0 < m) :
    Compatible (currentProfile (m := m) taxon 0) := by
  let i : Fin m := ⟨0,hm⟩
  let _ : Nonempty (Fin m) := ⟨i⟩
  let Q := currentProfile (m := m) taxon 0
  let emb : Fin m × Fin 4 → α × Option ℕ := fun p => Q p.1 p.2
  have hinj : Function.Injective emb := disjoint_initial_occurrences taxon
  let f := fun y => (Function.invFun emb y).2
  have heq : (fun j => Quartet.map f (Q j)) = fun _ : Fin m => (id : Fin 4 → Fin 4) := by
    funext j k
    change (Function.invFun emb (emb (j,k))).2 = k
    rw [Function.leftInverse_invFun hinj (j,k)]
  apply compatible_preimage Q f
  rw [heq]
  let q : Quartet (Fin 4) := id
  have hg : Quartet.Good q := Function.injective_id
  have hs : Quartet.SideSeparated q q :=
    ⟨false, true, by decide⟩
  obtain ⟨t, ht, he, hd, _⟩ := Tree.pairwise_tree q q hg hg hs
  refine ⟨t, ht, ?_, fun _ => hd⟩
  rw [he, Finset.union_self]
  ext x
  constructor
  · intro _
    exact Finset.mem_image.mpr ⟨(i,x), Finset.mem_univ _, rfl⟩
  · intro _
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

theorem first_bad_update {m : ℕ} (taxon : ℕ → α) (hm : 0 < m) :
    ¬Compatible (sourceProfile (m := m) taxon) ↔
    ∃ p < 4 * m, ¬FirstOccurrence taxon p ∧
      (∀ s ≤ p, Compatible (currentProfile (m := m) taxon s)) ∧
      ¬Compatible (currentProfile (m := m) taxon (p+1)) := by
  refine ⟨first_rejection taxon (initial_compatible taxon hm), ?_⟩
  rintro ⟨p, _, _, _, h⟩ hc
  exact h (compatible_prefix taxon (p+1) hc)

theorem leaf_separates (t : Tree α) (q : Quartet α) (y : α)
    (hy : y ∈ t.leaves) (hs : Tree.Separates {y} q) : t.Displays q := by
  induction t with
  | leaf x =>
    have he : y = x := Finset.mem_singleton.mp hy
    subst y
    exact hs
  | node l r il ir =>
    exact Or.inr ((Finset.mem_union.mp hy).imp il ir)

theorem private_reduction (Q : ι → Quartet α) (S : Finset α) (q : Quartet α)
    (hgood : Quartet.Good q) (hq : ∀ j, q j ∈ S)
    (hrest : ∀ i j, Q i j ∈ S.erase (q 0)) :
    (∃ t : ReachableNJ.Tree α, t.WellFormed ∧ t.leaves = S ∧ t.Displays q ∧ ∀ i, t.Displays (Q i)) ↔
      Feasible Q (S.erase (q 0)) := by
  have h1 : q 1 ≠ q 0 := fun h => (by decide : (1 : Fin 4) ≠ 0) (hgood h)
  have hn : (S.erase (q 0)).Nonempty := ⟨q 1,Finset.mem_erase.mpr ⟨h1,hq 1⟩⟩
  constructor
  · rintro ⟨t,ht,he,_,hd⟩
    obtain ⟨w,hw,hew,hdw⟩ := pullback_full _ id t ht hn
      (fun _ hx => he.symm ▸ (Finset.mem_erase.mp hx).2)
    exact ⟨w,hw,hew,fun i _ => hdw _ (hrest i) (hd i)⟩
  · rintro ⟨t,ht,he,hd⟩
    let f := fun x => if x = q 0 then q 1 else x
    have hf : ∀ x ∈ S, f x ∈ t.leaves := by
      intro x hx
      rw [he]
      unfold f
      split_ifs with h
      · exact Finset.mem_erase.mpr ⟨h1,hq 1⟩
      · exact Finset.mem_erase.mpr ⟨h,hx⟩
    obtain ⟨w,hw,hew,hdw⟩ := pullback_full _ f t ht ⟨q 0,hq 0⟩ hf
    refine ⟨w,hw,hew,hdw q hq ?_,?_⟩
    · have hy : q 1 ∈ t.leaves := he.symm ▸ Finset.mem_erase.mpr ⟨h1,hq 1⟩
      apply leaf_separates t _ (q 1) hy
      have hne : ∀ i j : Fin 4, i ≠ j → q i ≠ q j := fun _ _ h e => h (hgood e)
      left
      simp [Quartet.map,f,hne 2 0 (by decide), hne 2 1 (by decide),
        hne 3 0 (by decide), hne 3 1 (by decide)]
    · intro i
      apply hdw _ (fun j => (Finset.mem_erase.mp (hrest i j)).2)
      have hfq : Quartet.map f (Q i) = Q i := by
        funext j
        exact ite_eq_right (Finset.mem_erase.mp (hrest i j)).1
      rw [hfq]
      exact hd i (Or.inl ⟨hrest i 0, hrest i 1, Or.inl (hrest i 2)⟩)

theorem separates_identify (S : Finset α) (x y : α) (h : x ∈ S ↔ y ∈ S)
    (q : Quartet α) (hs : Tree.Separates S q) :
    Tree.Separates S (Quartet.map (identify x y) q) := by
  have he (z) : identify x y z ∈ S ↔ z ∈ S := by
    by_cases hz : z = y
    · subst z
      simpa [identify] using h
    · simp [identify,hz]
  simpa only [Tree.Separates, Quartet.map, Function.comp_apply, he] using hs

theorem leaf_no_display (x : α) (q : Quartet α) (hg : Quartet.Good q) :
    ¬Tree.Displays (.leaf x) q := by
  intro hd
  have h := displayed_side _ _ hd
  simp only [Tree.leaves, Finset.mem_singleton] at h
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact (by decide : (0 : Fin 4) ≠ 1) (hg (ha.trans hb.symm))
  · exact (by decide : (2 : Fin 4) ≠ 3) (hg (ha.trans hb.symm))

theorem displays_outside (t : Tree α) (x y : α) (hx : x ∉ t.leaves) (hy : y ∉ t.leaves)
    (q : Quartet α) (hd : t.Displays q) : t.Displays (Quartet.map (identify x y) q) := by
  induction t with
  | leaf z => exact separates_identify _ _ _ (iff_of_false hx hy) q hd
  | node l r il ir =>
    rcases hd with h | h | h
    · exact Or.inl (separates_identify _ _ _ (iff_of_false hx hy) q h)
    · exact Or.inr (Or.inl (il (fun a => hx (Finset.mem_union_left _ a))
        (fun a => hy (Finset.mem_union_left _ a)) h))
    · exact Or.inr (Or.inr (ir (fun a => hx (Finset.mem_union_right _ a))
        (fun a => hy (Finset.mem_union_right _ a)) h))

theorem singleton_tree (t : Tree α) (ht : t.WellFormed) (h : ¬2 ≤ t.leaves.card) :
    ∃ x, t = .leaf x := by
  cases t with
  | leaf x => exact ⟨x,rfl⟩
  | node l r =>
    rw [Tree.leaves, Finset.card_union_of_disjoint ht.2.2] at h
    have := Finset.card_pos.mpr (leaves_nonempty l)
    have := Finset.card_pos.mpr (leaves_nonempty r)
    omega

def Twins (t : Tree α) (x y : α) : Prop :=
  x ∈ t.leaves ∧ y ∈ t.leaves ∧ x ≠ y ∧
    ∀ q : Quartet α, Quartet.Good q → t.Displays q → t.Displays (Quartet.map (identify x y) q)

theorem twins_node (l r : Tree α) (hd : Disjoint l.leaves r.leaves) (x y : α)
    (h : Twins l x y ∨ Twins r x y) : Twins (.node l r) x y := by
  have hx : x ∈ (Tree.node l r).leaves := Finset.mem_union.mpr (h.imp And.left And.left)
  have hy : y ∈ (Tree.node l r).leaves :=
    Finset.mem_union.mpr (h.imp (fun z => z.2.1) (fun z => z.2.1))
  refine ⟨hx,hy,h.elim (fun z => z.2.2.1) (fun z => z.2.2.1),?_⟩
  intro q hg hq
  rcases hq with hs | hl | hr
  · exact Or.inl (separates_identify _ _ _ (iff_of_true hx hy) q hs)
  · rcases h with h | h
    · exact Or.inr (Or.inl (h.2.2.2 q hg hl))
    · have hx' := Finset.disjoint_left.mp hd.symm h.1
      have hy' := Finset.disjoint_left.mp hd.symm h.2.1
      exact Or.inr (Or.inl (displays_outside l x y hx' hy' q hl))
  · rcases h with h | h
    · exact Or.inr (Or.inr (displays_outside r x y (Finset.disjoint_left.mp hd h.1) (Finset.disjoint_left.mp hd h.2.1) q hr))
    · exact Or.inr (Or.inr (h.2.2.2 q hg hr))

theorem exists_twins (t : Tree α) (ht : t.WellFormed) (hn : 2 ≤ t.leaves.card) :
    ∃ x y, Twins t x y := by
  induction t with
  | leaf x => simp [Tree.leaves] at hn
  | node l r il ir =>
    by_cases hl : 2 ≤ l.leaves.card
    · obtain ⟨x,y,h⟩ := il ht.1 hl
      exact ⟨x,y,twins_node l r ht.2.2 x y (Or.inl h)⟩
    by_cases hr : 2 ≤ r.leaves.card
    · obtain ⟨x,y,h⟩ := ir ht.2.1 hr
      exact ⟨x,y,twins_node l r ht.2.2 x y (Or.inr h)⟩
    obtain ⟨x,rfl⟩ := singleton_tree l ht.1 hl
    obtain ⟨y,rfl⟩ := singleton_tree r ht.2.1 hr
    have hne : x ≠ y := by simpa [Tree.leaves] using ht.2.2
    have hx : x ∈ (Tree.node (.leaf x) (.leaf y)).leaves := by simp [Tree.leaves]
    have hy : y ∈ (Tree.node (.leaf x) (.leaf y)).leaves := by simp [Tree.leaves]
    refine ⟨x,y,hx,hy,hne,?_⟩
    intro q hg h
    rcases h with hs | hl | hr
    · exact Or.inl (separates_identify _ _ _ (iff_of_true hx hy) q hs)
    · exact False.elim (leaf_no_display x q hg hl)
    · exact False.elim (leaf_no_display y q hg hr)

theorem exact_progress (Q : ι → Quartet α) (S : Finset α)
    (hg : ∀ i, Quartet.Good (Q i)) (hm : ∀ i j, Q i j ∈ S)
    (hn : 2 ≤ S.card) (hf : Feasible Q S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Allowed Q S x y := by
  obtain ⟨t,ht,rfl,hd⟩ := hf
  obtain ⟨x,y,hx,hy,hne,hxy⟩ := exists_twins t ht hn
  have hne' : (t.leaves.erase y).Nonempty := ⟨x, Finset.mem_erase.mpr ⟨hne,hx⟩⟩
  obtain ⟨w,hw,he,hdisp⟩ := pullback_full _ id t ht hne'
    (fun _ hz => (Finset.mem_erase.mp hz).2)
  refine ⟨x,hx,y,hy,hne,w,hw,he,?_⟩
  intro i
  apply hdisp
  · intro j
    change identify x y (Q i j) ∈ _
    unfold identify
    split_ifs with h
    · exact Finset.mem_erase.mpr ⟨hne,hx⟩
    · exact Finset.mem_erase.mpr ⟨h,hm i j⟩
  · exact hxy (Q i) (hg i) (hd i (Or.inl ⟨hm i 0, hm i 1, Or.inl (hm i 2)⟩))

theorem exact_lift (Q : ι → Quartet α) (S : Finset α) (x y : α)
    (hx : x ∈ S) (hne : x ≠ y) (hm : ∀ i j, Q i j ∈ S)
    (ha : Allowed Q S x y) : Feasible Q S := by
  obtain ⟨t,ht,he,hd⟩ := ha
  have hf (z) (hz : z ∈ S) : identify x y z ∈ t.leaves := by
    rw [he]
    unfold identify
    split_ifs with h
    · exact Finset.mem_erase.mpr ⟨hne,hx⟩
    · exact Finset.mem_erase.mpr ⟨h,hz⟩
  obtain ⟨w,hw,hew,hdw⟩ := pullback_full S _ t ht ⟨x,hx⟩ hf
  exact ⟨w,hw,hew,fun i _ => hdw (Q i) (hm i) (hd i)⟩

theorem collapsed_side (t : ReachableNJ.Tree α) (q : Quartet α) (h : q 0 = q 1)
    (hm : q 0 ∈ t.leaves) (h2 : q 2 ≠ q 0) (h3 : q 3 ≠ q 0) : t.Displays q := by
  apply leaf_separates t q (q 0) hm
  left
  simp [h.symm,h2,h3]

theorem collapsed_conflict (t : ReachableNJ.Tree α) (q : Quartet α) (h : q 0 = q 2) :
    ¬ t.Displays q := by
  have hn (S : Finset α) : ¬Tree.Separates S q := by
    unfold Tree.Separates
    rw [h]
    tauto
  induction t with
  | leaf a => exact hn _
  | node l r il ir =>
    rintro (hs|hl|hr)
    · exact hn _ hs
    · exact il hl
    · exact ir hr

end ReachableNJ
