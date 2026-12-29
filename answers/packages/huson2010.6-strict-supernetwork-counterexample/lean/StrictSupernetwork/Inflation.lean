module

public import StrictSupernetwork.Termination

@[expose] public section

namespace StrictSupernetwork

variable {α β : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem fill_slots (s t : List (Split α)) (h : UniqueSlots s) :
    ∃ tail, UniqueSlots (s ++ tail) ∧ (∀ p ∈ tail, p ∈ t) ∧
      ∀ p ∈ t, Contains (s ++ tail) p := by
  induction t generalizing s with
  | nil => exact ⟨[], by simpa, by simp, by simp⟩
  | cons a t ih =>
    by_cases ha : Contains s a
    · obtain ⟨tail,hu,hp,hq⟩ := ih s h
      refine ⟨tail,hu,fun _ hm => List.mem_cons_of_mem _ (hp _ hm), ?_⟩
      intro p hm
      rcases List.mem_cons.mp hm with rfl|hm
      · obtain ⟨q,hq,he⟩ := ha
        exact ⟨q,List.mem_append_left _ hq,he⟩
      · exact hq _ hm
    · have plus : UniqueSlots (s ++ [a]) := by
        refine List.pairwise_append.mpr ⟨h, by simp, ?_⟩
        intro p hp q hq eq
        obtain rfl := List.mem_singleton.mp hq
        exact ha ⟨p,hp,eq.symm⟩
      obtain ⟨tail,hu,hp,hq⟩ := ih _ plus
      simp only [List.append_assoc,List.cons_append,List.nil_append] at hu hq
      refine ⟨a :: tail,hu,?_,?_⟩
      · intro p hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hp _ hm)
      · intro p hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact ⟨_,List.mem_append_right _ List.mem_cons_self,same_refl _⟩
        · exact hq _ hm

theorem complete_initial (P : List (InputTree α)) (s : List (Split α)) (h : UniqueSlots s)
    (hs : ∀ p ∈ s, ∃ T ∈ P, Occurs T p) :
    ∃ tail, UniqueSlots (s ++ tail) ∧ InitialEncoding P (s ++ tail) := by
  obtain ⟨tail,hu,hp,hq⟩ := fill_slots s (P.flatMap fun T => T.splits.toList) h
  refine ⟨tail,hu,?_,?_⟩
  · intro p hm
    rcases List.mem_append.mp hm with hm|hm
    · exact hs _ hm
    · obtain ⟨T, hT, h⟩ := List.mem_flatMap.mp (hp _ hm)
      exact ⟨T,hT,p,Finset.mem_toList.mp h,same_refl _⟩
  · intro T hT p hp
    exact hq _ (List.mem_flatMap.mpr ⟨T,hT,Finset.mem_toList.mpr hp⟩)

variable [DecidableEq β] [Fintype α]

omit [DecidableEq α] in
theorem lift_injective (f : α → β) (hs : Function.Surjective f) :
    Function.Injective (liftSet f) := by
  intro A B he
  ext x
  obtain ⟨a,rfl⟩ := hs x
  rw [← mem_liftSet, ← mem_liftSet f B, he]

omit [DecidableEq α] in
theorem lift_same_iff (f : α → β) (hs : Function.Surjective f) (p q : Split β) :
    SameSplit (liftSplit f p) (liftSplit f q) ↔ SameSplit p q := by
  refine ⟨?_,lift_same f p q⟩
  have inj : Function.Injective (liftSplit f) := by
    intro a b h
    exact Prod.ext (lift_injective f hs (congrArg Prod.fst h))
      (lift_injective f hs (congrArg Prod.snd h))
  rintro (h|h)
  · exact .inl (inj h)
  · exact .inr (inj h)

theorem lift_initial (f : α → β) (hs : Function.Surjective f)
    (P : List (InputTree β)) (s : List (Split β)) (hu : UniqueSlots s)
    (hi : InitialEncoding P s) :
    ∃ tail, UniqueSlots (s.map (liftSplit f) ++ tail) ∧
      InitialEncoding (P.map (inflateTree f)) (s.map (liftSplit f) ++ tail) := by
  apply complete_initial
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun {a b} h e => h ((lift_same_iff f hs a b).mp e)) hu)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨T,hT,t,ht,he⟩ := hi.1 q hq
    refine ⟨inflateTree f T, List.mem_map_of_mem hT,liftSplit f t,?_,lift_same f q t he⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,ht,rfl⟩)

theorem lift_legal (f : α → β) (hs : Function.Surjective f)
    (s : List (Split β)) (tail : List (Split α)) (m : Move β) (hm : LegalMove s m) :
    LegalMove (s.map (liftSplit f) ++ tail) (liftMove f m) := by
  obtain ⟨hp,hq,hx,hy,hz,h1,h2,hch⟩ := hm.rule
  have hi : m.i < (s.map (liftSplit f)).length := by simpa using hm.1
  have hj : m.j < (s.map (liftSplit f)).length := by simpa using hm.2.1
  have li : m.i < (s.map (liftSplit f) ++ tail).length := by rw [List.length_append]; omega
  have lj : m.j < (s.map (liftSplit f) ++ tail).length := by rw [List.length_append]; omega
  unfold liftMove
  refine ⟨li,lj,hm.2.2.1,?_,?_,(lift_valid_iff f hs _).mpr hp,(lift_valid_iff f hs _).mpr hq,
          (lift_valid_iff f hs _).mpr hx,(lift_valid_iff f hs _).mpr hy,(lift_rawZ_iff f hs _ _).mpr hz,
          ?_,?_,?_⟩
  · dsimp only
    rw [List.getD_eq_getElem _ _ li, List.getElem_append_left hi, List.getElem_map]
    exact lift_same f _ _ hm.inputs.1
  · dsimp only
    rw [List.getD_eq_getElem _ _ lj, List.getElem_append_left hj, List.getElem_map]
    exact lift_same f _ _ hm.inputs.2
  · simpa only [liftSplit,zFirst,lift_union] using lift_same f _ _ h1
  · simpa only [liftSplit,zSecond,lift_union] using lift_same f _ _ h2
  · simpa only [lift_same_iff f hs] using hch

theorem lift_trace (f : α → β) (hs : Function.Surjective f) (s : List (Split β))
    (tail : List (Split α)) (ms : List (Move β)) (hm : ValidTrace s ms) :
    ValidTrace (s.map (liftSplit f) ++ tail) (ms.map (liftMove f)) ∧
    runTrace (s.map (liftSplit f) ++ tail) (ms.map (liftMove f)) =
      (runTrace s ms).map (liftSplit f) ++ tail := by
  induction ms generalizing s with
  | nil => exact ⟨trivial,rfl⟩
  | cons m ms ih =>
    obtain ⟨hm,ht⟩ := hm
    have hi : m.i < (s.map (liftSplit f)).length := by simpa using hm.1
    have hj : m.j < ((s.map (liftSplit f)).set m.i (liftSplit f m.out1)).length := by
      simpa using hm.2.1
    have step : applyMove (s.map (liftSplit f) ++ tail) (liftMove f m) =
        (applyMove s m).map (liftSplit f) ++ tail := by
      simp only [applyMove,liftMove,List.map_set,List.set_append_left _ _ hi,
        List.set_append_left _ _ hj]
    simp only [List.map_cons,ValidTrace,runTrace,step]
    exact ⟨⟨lift_legal f hs s tail m hm,(ih _ ht).1⟩,(ih _ ht).2⟩


theorem inflated_run (f : α → β) (hs : Function.Surjective f) (U : Finset β)
    (P : List (InputTree β)) (s : List (Split β)) (ms : List (Move β))
    (hp : ValidProfile U P) (hn : ∀ T ∈ P, NoSingletonDomain T)
    (hu : UniqueSlots s) (hi : InitialEncoding P s) (hm : ValidTrace s ms) :
    ValidProfile (liftSet f U) (P.map (inflateTree f)) ∧
    ∃ tail rest,
      let a := s.map (liftSplit f) ++ tail
      let b := ms.map (liftMove f) ++ rest
      UniqueSlots a ∧ InitialEncoding (P.map (inflateTree f)) a ∧ ValidTrace a b ∧
      AtRest (runTrace a b) ∧
      ∀ p, Contains (runTrace s ms) p → FullOn U p → Unanimous P p →
        StrictOccurs (liftSet f U) (P.map (inflateTree f)) (runTrace a b) (liftSplit f p) := by
  have good : ValidProfile (liftSet f U) (P.map (inflateTree f)) := by
    intro T ht
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp ht
    refine ⟨inflate_tree_encoding f hs t (hp t h).1 (hn t h),?_⟩
    change liftSet f t.taxa ⊆ liftSet f U
    intro x hx
    exact (mem_liftSet _ _ _).mpr ((hp t h).2 ((mem_liftSet _ _ _).mp hx))
  obtain ⟨tail,hslots,hstart⟩ := lift_initial f hs P s hu hi
  obtain ⟨hl,he⟩ := lift_trace f hs s tail ms hm
  have w := (trace_persistence _ _ _ (initial_within good hstart) hl).1
  obtain ⟨rest,hr,ha,_⟩ := finish_after _ _ w
  refine ⟨good,tail,rest,hslots,hstart,(trace_append _ _ _).2.mpr ⟨hl,hr⟩,?_,?_⟩
  · simp only [(trace_append _ _ _).1]
    exact ha
  · intro p hc hf hsup
    have new : Contains (runTrace (s.map (liftSplit f) ++ tail)
        (ms.map (liftMove f))) (liftSplit f p) := by
      rw [he]
      obtain ⟨r,hr,he⟩ := hc
      exact ⟨liftSplit f r,List.mem_append_left _ (List.mem_map_of_mem hr),lift_same f _ _ he⟩
    have hfull := lift_full f U p hf
    obtain ⟨r,hmem,eq⟩ := (trace_persistence _ _ _ w hr).2 _ new hfull
    rw [(trace_append _ _ _).1]
    refine ⟨.inl ⟨r,hmem,eq.dom.symm.trans hfull,eq⟩,?_⟩
    intro T ht
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp ht
    exact inflate_support f hs t p (hsup t h)

section Example
omit [DecidableEq β]

theorem quartet_inflation (f : α → Taxon) (hs : Function.Surjective f) :
    ValidProfile (liftSet f «universe») (profile.map (inflateTree f)) ∧
    ∃ tail rest,
      let a := initial.map (liftSplit f) ++ tail
      let b := witnessTrace.map (liftMove f) ++ rest
      UniqueSlots a ∧ InitialEncoding (profile.map (inflateTree f)) a ∧ ValidTrace a b ∧
      AtRest (runTrace a b) ∧
      StrictOccurs (liftSet f «universe») (profile.map (inflateTree f)) (runTrace a b)
        (liftSplit f firstTarget) ∧
      StrictOccurs (liftSet f «universe») (profile.map (inflateTree f)) (runTrace a b)
        (liftSplit f secondTarget) ∧
      ¬ Compatible (liftSplit f firstTarget) (liftSplit f secondTarget) := by
  have hp : ValidProfile «universe» profile :=
    fun t ht => ⟨(input_trees_valid.1 t ht).1, Finset.subset_univ _⟩
  obtain ⟨hg,tail,rest,hu,hi,hm,hr,hsu⟩ := inflated_run f hs «universe» profile initial
    witnessTrace hp (fun t ht => (input_trees_valid.1 t ht).2)
    input_trees_valid.2.2.2 input_trees_valid.2.1 source_algorithm_trace.1
  have hP : Contains (runTrace initial witnessTrace) firstTarget := by
    rw [source_algorithm_trace.2.2.1]
    exact ⟨firstTarget, by decide +kernel, same_refl _⟩
  have hQ : Contains (runTrace initial witnessTrace) secondTarget := by
    rw [source_algorithm_trace.2.2.1]
    exact ⟨secondTarget, by decide +kernel, same_refl _⟩
  refine ⟨hg,tail,rest,hu,hi,hm,hr,hsu _ hP (by decide +kernel) strict_counterexample.1.2,
      hsu _ hQ (by decide +kernel) strict_counterexample.2.1.2,?_⟩
  exact (arbitrary_block_counterexample f hs).2.2.2.2.2.2.2.2.2

theorem large_sides (f : α → Taxon) (k : ℕ)
    (h : ∀ i, k ≤ (liftSet f {i}).card) (p : Split Taxon)
    (hp : p = firstTarget ∨ p = secondTarget)
    (T : InputTree α) (ht : T ∈ profile.map (inflateTree f)) :
    k ≤ (restrict (liftSplit f p) T.taxa).1.card ∧
    k ≤ (restrict (liftSplit f p) T.taxa).2.card := by
  have many (A : Finset Taxon) (ha : A.Nonempty) : k ≤ (liftSet f A).card := by
    obtain ⟨i,hi⟩ := ha
    apply (h i).trans (Finset.card_le_card _)
    intro x hx
    rw [mem_liftSet,Finset.mem_singleton] at hx
    exact (mem_liftSet _ _ _).mpr (hx.symm ▸ hi)
  have rel : ∀ q ∈ [firstTarget,secondTarget], ∀ t ∈ profile, Relevant t q := by decide +kernel
  obtain ⟨t,hT,rfl⟩ := List.mem_map.mp ht
  obtain ⟨e,d⟩ := rel p (by simp [hp]) t hT
  change k ≤ (restrict (liftSplit f p) (liftSet f t.taxa)).1.card ∧
    k ≤ (restrict (liftSplit f p) (liftSet f t.taxa)).2.card
  rw [lift_restrict]
  exact ⟨many _ e,many _ d⟩

end Example

end StrictSupernetwork
