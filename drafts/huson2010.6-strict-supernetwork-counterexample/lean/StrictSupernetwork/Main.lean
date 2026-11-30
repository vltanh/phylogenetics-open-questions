import StrictSupernetwork.Defs

/-! Strict supernetwork counterexample with finite certificates checked by kernel
    reduction, plus the general persistence, inflation, and coverage proofs. -/
namespace StrictSupernetwork
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

/-- Paper Theorem 1: every input is the complete split encoding of a quartet. -/
theorem input_trees_valid :
    (∀ T ∈ profile, TreeEncoding T ∧ NoSingletonDomain T) ∧
    InitialEncoding profile initial ∧ initial.length = 16 ∧
    initial.Pairwise (fun p q => ¬ SameSplit p q) := by
  decide +kernel

/-- Paper Theorem 1: the literal fixed-array Z trace is productive and valid. -/
theorem source_algorithm_trace :
    ValidTrace initial witnessTrace ∧ witnessTrace.length = 14 ∧
    runTrace initial witnessTrace = terminal ∧
    (∀ p ∈ terminal, ValidSplit p ∧ FullOn «universe» p) := by
  decide +kernel

/-- Paper Theorem 1: the two incompatible splits survive the strict filter. -/
theorem strict_counterexample :
    StrictOccurs «universe» profile terminal firstTarget ∧
    StrictOccurs «universe» profile terminal secondTarget ∧
    ¬ Compatible firstTarget secondTarget := by
  decide +kernel

private def pendantCandidates : List (Split Taxon) :=
  (List.finRange 5).map (fun x => ({x}, «universe».erase x))

private def outputCandidates : List (Split Taxon) :=
  let oriented := terminal ++ pendantCandidates
  oriented ++ oriented.map flip

private theorem mem_outputCandidates {p : Split Taxon}
    (h : OutputOccurs «universe» terminal p) : p ∈ outputCandidates := by
  have add_orientations (q : Split Taxon)
      (hq : q ∈ terminal ++ pendantCandidates)
      (hs : SameSplit p q) : p ∈ outputCandidates := by
    rcases hs with h | h
    · subst p
      exact List.mem_append_left _ hq
    · subst p
      exact List.mem_append_right _ (List.mem_map_of_mem hq)
  rcases h with ⟨q, hq, _, hs⟩ | ⟨q, hq, hs⟩
  · exact add_orientations q (List.mem_append_left _ hq) hs
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    exact add_orientations _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_finRange x))) hs

/-- Paper Theorem 1: exactly the five pendants and the two crossing splits remain. -/
theorem exact_strict_output :
    ∀ p : Split Taxon, StrictOccurs «universe» profile terminal p ↔
      ∃ q ∈ strictSeven, SameSplit p q := by
  have forward : ∀ p ∈ outputCandidates, StrictOccurs «universe» profile terminal p →
      ∃ q ∈ strictSeven, SameSplit p q := by decide +kernel
  have backward : ∀ q ∈ strictSeven,
      StrictOccurs «universe» profile terminal q ∧
      StrictOccurs «universe» profile terminal (flip q) := by decide +kernel
  intro p
  constructor
  · intro hp
    exact forward p (mem_outputCandidates hp.1) hp
  · rintro ⟨q, hq, h | h⟩ <;> subst p
    · exact (backward q hq).1
    · exact (backward q hq).2

section General
variable {α : Type*} [DecidableEq α]

/-- Paper Lemma 2: a complete first split cannot be enlarged by a valid Z move. -/
theorem full_first_persists (U : Finset α) (p q : Split α)
    (hp : FullOn U p) (hq : support q ⊆ U) (hz : RawZ p q) :
    zFirst p q = p := by
  have hsub : q.2 ⊆ p.2 := by
    intro x hx
    have hU : x ∈ U := hq (Finset.mem_union_right q.1 hx)
    have hparts : x ∈ p.1 ∨ x ∈ p.2 := by
      have : x ∈ support p := by rw [hp]; exact hU
      simpa only [support, Finset.mem_union] using this
    rcases hparts with hleft | hright
    · exact False.elim (Finset.disjoint_left.mp hz.2.1 hleft hx)
    · exact hright
  apply Prod.ext
  · rfl
  · exact Finset.union_eq_left.mpr hsub

/-- Paper Lemma 2: a complete second split cannot be enlarged either. -/
theorem full_second_persists (U : Finset α) (p q : Split α)
    (hp : support p ⊆ U) (hq : FullOn U q) (hz : RawZ p q) :
    zSecond p q = q := by
  have hsub : p.1 ⊆ q.1 := by
    intro x hx
    have hU : x ∈ U := hp (Finset.mem_union_left p.2 hx)
    have hparts : x ∈ q.1 ∨ x ∈ q.2 := by
      have : x ∈ support q := by rw [hq]; exact hU
      simpa only [support, Finset.mem_union] using this
    rcases hparts with hleft | hright
    · exact hleft
    · exact False.elim (Finset.disjoint_left.mp hz.2.1 hx hright)
  apply Prod.ext
  · exact Finset.union_eq_right.mpr hsub
  · rfl

theorem tree_encoding_compatible_occurrences (T : InputTree α) (hT : TreeEncoding T) :
    CompatibleOccurrences T := by
  intro p q hp hq
  obtain ⟨p0, hp0, hp⟩ := hp
  obtain ⟨q0, hq0, hq⟩ := hq
  have h := hT.2.1 p0 hp0 q0 hq0
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] <;>
    simp only [Compatible, flip] at h ⊢ <;> tauto

/-- Paper Theorem 4: four-cell taxon coverage restores the strict guarantee. -/
theorem four_cell_coverage_suffices (U : Finset α) (P : List (InputTree α))
    (hcover : FourCellCoverage U P)
    (htrees : ∀ T ∈ P, TreeEncoding T)
    (p q : Split α) (hvp : ValidSplit p) (hfp : FullOn U p)
    (hvq : ValidSplit q) (hfq : FullOn U q)
    (hsp : Unanimous P p) (hsq : Unanimous P q) : Compatible p q := by
  by_contra hbad
  obtain ⟨T, hT, hcross⟩ := hcover p q hvp hfp hvq hfq hbad
  have rp : Relevant T p := by
    constructor
    · by_contra hn
      have he : p.1 ∩ T.taxa = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      apply hcross
      left
      simp [restrict, he]
    · by_contra hn
      have he : p.2 ∩ T.taxa = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      apply hcross
      right; right; left
      simp [restrict, he]
  have rq : Relevant T q := by
    constructor
    · by_contra hn
      have he : q.1 ∩ T.taxa = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      apply hcross
      left
      simp [restrict, he]
    · by_contra hn
      have he : q.2 ∩ T.taxa = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      apply hcross
      right; left
      simp [restrict, he]
  exact hcross (tree_encoding_compatible_occurrences T (htrees T hT)
    _ _ (hsp T hT rp) (hsq T hT rq))

end General

section Inflation
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α]

@[simp] theorem mem_liftSet (f : α → β) (A : Finset β) (x : α) :
    x ∈ liftSet f A ↔ f x ∈ A := by simp [liftSet]

@[simp] theorem lift_union (f : α → β) (A B : Finset β) :
    liftSet f (A ∪ B) = liftSet f A ∪ liftSet f B := by ext x; simp

@[simp] theorem lift_inter (f : α → β) (A B : Finset β) :
    liftSet f (A ∩ B) = liftSet f A ∩ liftSet f B := by ext x; simp

 theorem lift_nonempty_iff (f : α → β) (hs : Function.Surjective f) (A : Finset β) :
    (liftSet f A).Nonempty ↔ A.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f x, (mem_liftSet f A x).mp hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, (mem_liftSet f A x).mpr hy⟩

 theorem lift_disjoint_iff (f : α → β) (hs : Function.Surjective f) (A B : Finset β) :
    Disjoint (liftSet f A) (liftSet f B) ↔ Disjoint A B := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h y hyA hyB
    obtain ⟨x, rfl⟩ := hs y
    exact h (by simpa using hyA) (by simpa using hyB)
  · intro h x hxA hxB
    exact h ((mem_liftSet f A x).mp hxA) ((mem_liftSet f B x).mp hxB)

 theorem lift_valid_iff (f : α → β) (hs : Function.Surjective f) (p : Split β) :
    ValidSplit (liftSplit f p) ↔ ValidSplit p := by
  simp only [ValidSplit, liftSplit, lift_nonempty_iff f hs, lift_disjoint_iff f hs]

 theorem lift_compatible_iff (f : α → β) (hs : Function.Surjective f) (p q : Split β) :
    Compatible (liftSplit f p) (liftSplit f q) ↔ Compatible p q := by
  simp only [Compatible, liftSplit, lift_disjoint_iff f hs]

 theorem lift_rawZ_iff (f : α → β) (hs : Function.Surjective f) (p q : Split β) :
    RawZ (liftSplit f p) (liftSplit f q) ↔ RawZ p q := by
  simp only [RawZ, liftSplit, ← lift_inter, lift_nonempty_iff f hs,
    lift_disjoint_iff f hs]

 theorem lift_full (f : α → β) (U : Finset β) (p : Split β) (hp : FullOn U p) :
    FullOn (liftSet f U) (liftSplit f p) := by
  simpa only [FullOn, support, liftSplit, ← lift_union] using congrArg (liftSet f) hp

 theorem lift_same (f : α → β) (p q : Split β) (h : SameSplit p q) :
    SameSplit (liftSplit f p) (liftSplit f q) := by
  rcases h with h | h
  · left; exact congrArg (liftSplit f) h
  · right; simpa only [liftSplit, flip] using congrArg (liftSplit f) h

 theorem lift_restrict (f : α → β) (p : Split β) (U : Finset β) :
    restrict (liftSplit f p) (liftSet f U) = liftSplit f (restrict p U) := by
  simp [restrict, liftSplit]

 theorem inflate_support (f : α → β) (hs : Function.Surjective f)
    (T : InputTree β) (p : Split β) (h : Supported T p) :
    Supported (inflateTree f T) (liftSplit f p) := by
  intro hr
  have hr' : Relevant T p := by
    simpa only [Relevant, inflateTree, liftSplit, ← lift_inter,
      lift_nonempty_iff f hs] using hr
  obtain ⟨q, hq, heq⟩ := h hr'
  refine ⟨liftSplit f q, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  · change SameSplit (restrict (liftSplit f p) (liftSet f T.taxa)) (liftSplit f q)
    rw [lift_restrict]
    exact lift_same f _ _ heq

 theorem compatible_symm (p q : Split α) (h : Compatible p q) : Compatible q p := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr h.symm))

 theorem compatible_pendant (p : Split α) (hp : ValidSplit p)
    (U : Finset α) (x : α) : Compatible p ({x}, U.erase x) := by
  by_cases hx : x ∈ p.1
  · right; right; left
    apply Finset.disjoint_left.mpr
    intro y hy hsingleton
    have hyx : y = x := Finset.mem_singleton.mp hsingleton
    subst y
    exact Finset.disjoint_left.mp hp.2.2 hx hy
  · left
    simpa only [Finset.disjoint_singleton_right] using hx

 theorem pendant_valid (U : Finset α) (x : α) (hx : x ∈ U)
    (hy : ∃ y ∈ U, y ≠ x) :
    ValidSplit ({x}, U.erase x) ∧ FullOn U ({x}, U.erase x) := by
  obtain ⟨y, hy, hne⟩ := hy
  constructor
  · refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
    · exact ⟨y, Finset.mem_erase.mpr ⟨hne, hy⟩⟩
    · simp
  · change {x} ∪ U.erase x = U
    simpa only [Finset.singleton_union] using Finset.insert_erase hx

/-- Adding arbitrary nonempty taxon blocks really gives tree split encodings. -/
theorem inflate_tree_encoding (f : α → β) (hs : Function.Surjective f)
    (T : InputTree β) (ht : TreeEncoding T) (hn : NoSingletonDomain T) :
    TreeEncoding (inflateTree f T) := by
  have hp : ∀ x ∈ liftSet f T.taxa,
      ValidSplit ({x}, (liftSet f T.taxa).erase x) ∧
      FullOn (liftSet f T.taxa) ({x}, (liftSet f T.taxa).erase x) := by
    intro x hx
    obtain ⟨y, hy, hne⟩ := hn (f x) ((mem_liftSet f T.taxa x).mp hx)
    obtain ⟨z, rfl⟩ := hs y
    apply pendant_valid _ _ hx
    refine ⟨z, (mem_liftSet f T.taxa z).mpr hy, ?_⟩
    intro heq
    exact hne (congrArg f heq)
  have hv : ∀ p ∈ (inflateTree f T).splits,
      ValidSplit p ∧ FullOn (liftSet f T.taxa) p := by
    intro p hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
      exact ⟨(lift_valid_iff f hs q).mpr (ht.1 q hq).1,
        lift_full f _ _ (ht.1 q hq).2⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
      exact hp x hx
  refine ⟨hv, ?_, ?_⟩
  · intro p hp' q hq'
    rcases Finset.mem_union.mp hp' with hp' | hp'
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp'
      rcases Finset.mem_union.mp hq' with hq' | hq'
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq'
        exact (lift_compatible_iff f hs a b).mpr (ht.2.1 a ha b hb)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq'
        exact compatible_pendant _ ((lift_valid_iff f hs a).mpr (ht.1 a ha).1) _ x
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp'
      exact compatible_symm _ _ (compatible_pendant q (hv q hq').1 _ x)
  · intro x hx
    refine ⟨({x}, (liftSet f T.taxa).erase x), ?_, Or.inl rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

end Inflation

/-- Paper Theorem 3: arbitrary nonempty blocks preserve all decisive features of
    the two-step counterexample prefix, including the genuine input trees. -/
theorem arbitrary_block_counterexample {α : Type*} [DecidableEq α] [Fintype α]
    (f : α → Taxon) (hs : Function.Surjective f) :
    (∀ T ∈ profile.map (inflateTree f), TreeEncoding T) ∧
    RawZ (liftSplit f (splitOf [0,3] [1,2]))
      (liftSplit f (splitOf [0,1] [2,4])) ∧
    RawZ (liftSplit f (splitOf [0,2] [1,3]))
      (liftSplit f (splitOf [0,1] [3,4])) ∧
    zSecond (liftSplit f (splitOf [0,3] [1,2]))
      (liftSplit f (splitOf [0,1] [2,4])) = liftSplit f firstTarget ∧
    zSecond (liftSplit f (splitOf [0,2] [1,3]))
      (liftSplit f (splitOf [0,1] [3,4])) = liftSplit f secondTarget ∧
    FullOn (liftSet f «universe») (liftSplit f firstTarget) ∧
    FullOn (liftSet f «universe») (liftSplit f secondTarget) ∧
    Unanimous (profile.map (inflateTree f)) (liftSplit f firstTarget) ∧
    Unanimous (profile.map (inflateTree f)) (liftSplit f secondTarget) ∧
    ¬ Compatible (liftSplit f firstTarget) (liftSplit f secondTarget) := by
  have z1 : RawZ (splitOf [0,3] [1,2]) (splitOf [0,1] [2,4]) := by decide
  have z2 : RawZ (splitOf [0,2] [1,3]) (splitOf [0,1] [3,4]) := by decide
  have o1 : zSecond (splitOf [0,3] [1,2]) (splitOf [0,1] [2,4]) = firstTarget := by decide
  have o2 : zSecond (splitOf [0,2] [1,3]) (splitOf [0,1] [3,4]) = secondTarget := by decide
  have hf1 : FullOn «universe» firstTarget := by decide
  have hf2 : FullOn «universe» secondTarget := by decide
  have hu1 : Unanimous profile firstTarget := strict_counterexample.1.2
  have hu2 : Unanimous profile secondTarget := strict_counterexample.2.1.2
  refine ⟨?_, (lift_rawZ_iff f hs _ _).mpr z1,
    (lift_rawZ_iff f hs _ _).mpr z2, ?_, ?_,
    lift_full f _ _ hf1, lift_full f _ _ hf2, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    exact inflate_tree_encoding f hs T0 (input_trees_valid.1 T0 hT0).1
      (input_trees_valid.1 T0 hT0).2
  · simpa only [zSecond, liftSplit, lift_union] using congrArg (liftSplit f) o1
  · simpa only [zSecond, liftSplit, lift_union] using congrArg (liftSplit f) o2
  · intro T hT
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    exact inflate_support f hs T0 _ (hu1 T0 hT0)
  · intro T hT
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    exact inflate_support f hs T0 _ (hu2 T0 hT0)
  · intro hc
    exact strict_counterexample.2.2 ((lift_compatible_iff f hs _ _).mp hc)

end StrictSupernetwork
