module
public import BackboneSplits.Sources

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α : Type*} [DecidableEq α]
variable {T X U W : SplitFamily α} {V s t u v : Finset α} {a : α}

lemma binary_children (hT : Binary V a T) (hs : s ∈ T) (hcard : s.card ≠ 1) :
    ∃ u ∈ T, ∃ v ∈ T, Disjoint u v ∧ u ∪ v = s := by
  obtain ⟨x,hx⟩ := binary_nonempty hT hs
  let F := T.filter (· ⊂ s)
  have hh : F.Nonempty := by
    refine ⟨{x},mem_filter.mpr ⟨hT.2.2.2.1 _ (binary_sub hT hs hx)
      (fun h => binary_no hT hs (h ▸ hx)),Finset.ssubset_iff_subset_ne.mpr
        ⟨singleton_subset_iff.mpr hx,fun h => hcard ?_⟩⟩⟩
    rw [← h,card_singleton]
  obtain ⟨u,hu,hmax⟩ := exists_max_image F card hh
  obtain ⟨hut,hus⟩ := mem_filter.mp hu
  have hn : (s \ u).Nonempty := sdiff_nonempty.mpr hus.2
  have hv : s \ u ⊆ V := sdiff_subset.trans (binary_sub hT hs)
  have ha : a ∉ s \ u := fun h => binary_no hT hs (mem_sdiff.mp h).1
  refine ⟨u,hut,s \ u,binary_maximal hT hn hv ha ?_,disjoint_sdiff_self_right,
    union_sdiff_of_subset hus.1⟩
  intro t ht
  rcases binary_nested hT _ hs _ ht with hst|hts|hd
  · exact .inl (sdiff_subset.trans hst)
  · by_cases hsu : s ⊆ t
    · exact .inl (sdiff_subset.trans hsu)
    rcases binary_nested hT _ hut _ ht with hut'|htu|hd
    · have he := eq_of_subset_of_card_le hut' (hmax t (mem_filter.mpr ⟨ht,hts,hsu⟩))
      subst t
      exact .inr (.inr disjoint_sdiff_self_left)
    · exact .inr (.inr (Disjoint.mono_right htu disjoint_sdiff_self_left))
    · exact .inr (.inl fun _ hy => mem_sdiff.mpr ⟨hts hy,fun hu => disjoint_left.mp hd hu hy⟩)
  · exact .inr (.inr (Disjoint.mono_left sdiff_subset hd))

lemma level_complete (hT : Binary V a T) (hx : T ⊆ X) (hs : s ∈ T)
    {n : ℕ} (hle : s.card ≤ n) : s ∈ level X n := by
  induction n generalizing s with
  | zero =>
    have h : 0 < s.card := card_pos.mpr (binary_nonempty hT hs)
    omega
  | succ n ih =>
    rw [level,mem_filter]
    refine ⟨hx hs,or_iff_not_imp_left.mpr fun hcard => ?_⟩
    obtain ⟨u,hu,v,hv,hd,rfl⟩ := binary_children hT hs hcard
    rw [card_union_of_disjoint hd] at hle
    have h1 := card_pos.mpr (binary_nonempty hT hu)
    have h2 := card_pos.mpr (binary_nonempty hT hv)
    exact ⟨u,ih hu (by omega),v,ih hv (by omega),hd,rfl⟩

private structure Rooted (X : SplitFamily α) (s : Finset α) (T : SplitFamily α) : Prop where
  allowed : T ⊆ X
  root : s ∈ T
  singleton : ∀ x ∈ s, {x} ∈ T
  sub : ∀ t ∈ T, t ⊆ s
  pos : ∀ t ∈ T, t.Nonempty
  nested : Nested T
  size : T.card = 2*s.card - 1

private lemma combine (hu : Rooted X u U) (hv : Rooted X v W) (hd : Disjoint u v)
    (hs : u ∪ v ∈ X) : Rooted X (u ∪ v) (insert (u ∪ v) (U ∪ W)) := by
  have hne := hu.pos _ hu.root
  have hne' := hv.pos _ hv.root
  have hd' (s : Finset α) (h : s ∈ U) (t : Finset α) (h' : t ∈ W) :
      Disjoint s t := hd.mono (hu.sub s h) (hv.sub t h')
  have hdis : Disjoint U W := disjoint_left.mpr fun s hs ht =>
    (hu.pos s hs).ne_empty (disjoint_self.mp (hd' _ hs _ ht))
  have hn : u ∪ v ∉ U ∪ W := by
    intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨x,hx⟩ := hne'
      exact disjoint_left.mp hd (hu.sub _ h (mem_union_right _ hx)) hx
    obtain ⟨x,hx⟩ := hne
    exact disjoint_left.mp hd hx (hv.sub _ h (mem_union_left _ hx))
  have hsub (s : Finset α) (h : s ∈ insert (u ∪ v) (U ∪ W)) : s ⊆ u ∪ v := by
    rcases mem_insert.mp h with rfl|h
    · exact Subset.rfl
    rcases mem_union.mp h with h|h
    · exact (hu.sub _ h).trans subset_union_left
    · exact (hv.sub _ h).trans subset_union_right
  refine ⟨insert_subset hs (union_subset hu.allowed hv.allowed),mem_insert_self _ _,?_,hsub,?_,?_,?_⟩
  · intro x hx
    exact mem_insert_of_mem (mem_union.mpr ((mem_union.mp hx).imp (hu.singleton x) (hv.singleton x)))
  · intro t ht
    rcases mem_insert.mp ht with rfl|h
    · exact hne.mono subset_union_left
    exact (mem_union.mp h).elim (hu.pos _) (hv.pos _)
  · intro s hs t ht
    rcases mem_insert.mp hs with rfl|hs'
    · exact .inr (.inl (hsub _ ht))
    rcases mem_insert.mp ht with rfl|ht'
    · exact .inl (hsub _ hs)
    rcases mem_union.mp hs' with h|h <;> rcases mem_union.mp ht' with h'|h'
    · exact hu.nested _ h _ h'
    · exact .inr (.inr (hd' _ h _ h'))
    · exact .inr (.inr (hd' _ h' _ h).symm)
    · exact hv.nested _ h _ h'
  · rw [card_insert_of_notMem hn,card_union_of_disjoint hdis,hu.size,hv.size,card_union_of_disjoint hd]
    have := card_pos.mpr hne
    have := card_pos.mpr hne'
    omega

private lemma level_sound {n : ℕ} (hs : s ∈ level X n) : ∃ T, Rooted X s T := by
  induction n generalizing s with
  | zero => simp [level] at hs
  | succ n ih =>
    rw [level,mem_filter] at hs
    obtain ⟨hs,h|⟨u,hu,v,hv,hd,rfl⟩⟩ := hs
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h
      refine ⟨{{x}},singleton_subset_iff.mpr hs,mem_singleton_self _,?_,?_,?_,?_,by simp⟩
      · simp
      · simp
      · simp
      · simp [Nested]
    obtain ⟨U,hU⟩ := ih hu
    obtain ⟨W,hW⟩ := ih hv
    exact ⟨_,combine hU hW hd hs⟩

lemma feasible_iff : feasible V a X ↔ ∃ T, Binary V a T ∧ T ⊆ X := by
  constructor
  · rintro ⟨ha,hcard,h⟩
    obtain ⟨T,ht⟩ := level_sound h
    refine ⟨T,⟨ha,hcard,?_,?_,ht.root,ht.nested,?_⟩,ht.allowed⟩
    · intro s hs
      exact ⟨ht.pos _ hs,(ht.sub _ hs).trans (erase_subset _ _),
        fun h' => notMem_erase _ _ (ht.sub _ hs h')⟩
    · exact fun x hx hne => ht.singleton _ (mem_erase.mpr ⟨hne,hx⟩)
    · rw [ht.size,card_erase_of_mem ha]
      omega
  rintro ⟨T,hT,hx⟩
  exact ⟨hT.1,hT.2.1,level_complete hT hx hT.2.2.2.2.1 (card_erase_of_mem hT.1).le⟩

lemma prune_iff (s : Finset α) :
    s ∈ prune V a X ↔ ∃ T, Binary V a T ∧ T ⊆ X ∧ s ∈ T := by
  classical
  rw [prune,mem_filter,feasible_iff]
  constructor
  · rintro ⟨_,hn,hv,ha,T,ht,hsub⟩
    exact ⟨T,ht,fun _ h => (mem_filter.mp (hsub h)).1,
      binary_maximal ht hn hv ha (fun _ h => (mem_filter.mp (hsub h)).2)⟩
  rintro ⟨T,ht,hsub,hs⟩
  exact ⟨hsub hs,binary_nonempty ht hs,binary_sub ht hs,binary_no ht hs,_,ht,
    fun _ h => mem_filter.mpr ⟨hsub h,binary_nested ht _ hs _ h⟩⟩

private lemma marked_fill (h : Marked V a X s) :
    s ∈ level X (V.card - 1) ∧
    ∀ U, Rooted X s U → ∃ T, Binary V a T ∧ T ⊆ X ∧ U ⊆ T := by
  induction h with
  | root hf =>
    refine ⟨hf.2.2,fun U hu => ⟨U,⟨hf.1,hf.2.1,?_,?_,hu.root,hu.nested,?_⟩,
      hu.allowed,Subset.rfl⟩⟩
    · intro t ht
      exact ⟨hu.pos _ ht,(hu.sub _ ht).trans (erase_subset _ _),
        fun hh => notMem_erase _ _ (hu.sub _ ht hh)⟩
    · exact fun x hx hne => hu.singleton _ (mem_erase.mpr ⟨hne,hx⟩)
    · rw [hu.size,card_erase_of_mem hf.1]
      omega
  | @child u v _ hd hu hv ih =>
    refine ⟨hu,fun U hU => ?_⟩
    obtain ⟨W,hW⟩ := level_sound hv
    obtain ⟨B,hB⟩ := level_sound ih.1
    obtain ⟨T,hT,hX,he⟩ := ih.2 _ (combine hU hW hd (hB.allowed hB.root))
    exact ⟨T,hT,hX,fun _ ht => he (mem_insert_of_mem (mem_union_left _ ht))⟩

private lemma descend {s : Finset α} (hT : Binary V a T) (hx : T ⊆ X) (ht : t ∈ T)
    (hs : s ∈ T) (hm : Marked V a X s) (hsub : t ⊆ s) : Marked V a X t := by
  by_cases he : t = s
  · exact he.symm ▸ hm
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,he⟩)
  have htpos := card_pos.mpr (binary_nonempty hT ht)
  obtain ⟨u,hu,v,hv,hd,hunion⟩ := binary_children hT hs (by omega)
  have hu' := card_pos.mpr (binary_nonempty hT hu)
  have hv' := card_pos.mpr (binary_nonempty hT hv)
  have sum : s.card = u.card + v.card := hunion ▸ card_union_of_disjoint hd
  have prod (w) (hw : w ∈ T) : w ∈ level X (V.card - 1) := by
    apply level_complete hT hx hw
    rw [← card_erase_of_mem hT.1]
    exact card_le_card (fun _ hz => mem_erase.mpr ⟨fun h => binary_no hT hw (h ▸ hz),
      binary_sub hT hw hz⟩)
  have side : t ⊆ u ∨ t ⊆ v := by
    rcases binary_nested hT _ ht _ hu with h|h|h
    · exact Or.inl h
    · rcases binary_nested hT _ ht _ hv with h'|h'|h'
      · exact Or.inr h'
      · exact False.elim (he (Subset.antisymm hsub (hunion ▸ union_subset h h')))
      · exact Or.inl fun z hz => (mem_union.mp (show z ∈ u ∪ v from hunion.symm ▸ hsub hz)).resolve_right
          (fun hzv => disjoint_left.mp h' hz hzv)
    · exact Or.inr fun z hz => (mem_union.mp (show z ∈ u ∪ v from hunion.symm ▸ hsub hz)).resolve_left
        (fun hzu => disjoint_left.mp h hz hzu)
  rcases side with h|h
  · exact descend hT hx ht hu (.child (by rw [hunion]; exact hm) hd (prod _ hu) (prod _ hv)) h
  · exact descend hT hx ht hv (.child (by rw [union_comm,hunion];exact hm) hd.symm
      (prod _ hv) (prod _ hu)) h
termination_by s.card
decreasing_by all_goals omega

lemma mark_iff (s : Finset α) : Marked V a X s ↔ s ∈ prune V a X := by
  rw [prune_iff]
  constructor
  · intro hm
    obtain ⟨hl,hfill⟩ := marked_fill hm
    obtain ⟨U,hU⟩ := level_sound hl
    obtain ⟨T,hT,hx,hsub⟩ := hfill U hU
    exact ⟨T,hT,hx,hsub hU.root⟩
  rintro ⟨T,hT,hx,hs⟩
  refine descend hT hx hs hT.2.2.2.2.1 (.root (feasible_iff.mpr ⟨T,hT,hx⟩)) ?_
  exact fun _ hz => mem_erase.mpr ⟨fun h => binary_no hT hs (h ▸ hz),binary_sub hT hs hz⟩

end BackboneSplitsProof
