import GlobalHierarchy

namespace ConditionalColless.Grafting
open Finset Subsets

/-- Any two required clades are nested or disjoint. -/
def Compatible (K : Finset (Finset ℕ)) :=
  ∀ A∈K,∀ B∈K,A⊆B ∨ B⊆A ∨ Disjoint A B

/-- Keep clades that impose a restriction on a binary tree of label set D. -/
def essential (K : Finset (Finset ℕ)) (D : Finset ℕ) :=
  K.filter fun C=>C⊆D ∧ C≠D ∧ 2≤C.card

theorem Site.expand_contract_compat (s : Site) {C : Finset ℕ} (h:s.taxa⊆C ∨ Disjoint C s.taxa) :
    s.expand (s.contract C)=C := by
  rcases h with sub|dis
  · exact s.expand_contract_of_subset sub
  · rw [s.contract_of_disjoint dis,Site.expand,if_neg];exact fun ha=>disjoint_left.mp dis ha s.anchor_mem

private theorem paired_card (s : Site) {C : Finset ℕ} (h:s.taxa⊆C ∨ Disjoint C s.taxa)
    (proper:C≠s.taxa) (many:2≤C.card) : 2≤(s.contract C).card := by
  rcases h with sub|dis
  · obtain ⟨y,hy,out⟩ := not_subset.mp (show ¬C⊆s.taxa from fun o=>proper (Subset.antisymm o sub))
    have a := (s.anchor_contract C).mpr (sub s.anchor_mem)
    have b : y∈s.contract C := mem_sdiff.mpr ⟨hy,fun h=>out (mem_erase.mp h).2⟩
    exact one_lt_card.mpr ⟨_,a,_,b,fun eq=>out (eq ▸ s.anchor_mem)⟩
  · rwa [s.contract_of_disjoint dis]

/-- Every compatible family of proper nontrivial clades admits an actual graft
description. The construction contracts a minimum-cardinality remaining clade. -/
theorem plan_complete (D : Finset ℕ) (K : Finset (Finset ℕ)) (nonempty:D.Nonempty)
    (legal:∀ C∈K,C⊆D ∧ C≠D ∧ 2≤C.card) (comp:Compatible K) : Nonempty (Plan D K) := by
  classical
  suffices more : ∀ n,∀ (X:Finset ℕ) (F:Finset (Finset ℕ)),F.card=n → X.Nonempty →
      (∀ C∈F,C⊆X ∧ C≠X ∧ 2≤C.card) → Compatible F → Nonempty (Plan X F) from
    more _ D K rfl nonempty legal comp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X F size xn law compat
    by_cases emp:F=∅
    · subst F;exact ⟨Plan.star X xn⟩
    obtain ⟨S,sm,minimal⟩ := exists_min_image F Finset.card (nonempty_iff_ne_empty.mpr emp)
    have few := (law S sm).2.2
    let s : Site := ⟨S,card_pos.mp (by omega)⟩
    let D' := s.contract X
    let K' := (F.erase S).image s.contract
    have reduced (C) (cm:C∈F.erase S) : S⊆C ∨ Disjoint C S := by
      rcases compat C (mem_erase.mp cm).2 S sm with lt|gt|dis
      · exact False.elim ((mem_erase.mp cm).1 (eq_of_subset_of_card_le lt (minimal C (mem_erase.mp cm).2)))
      · exact Or.inl gt
      · exact Or.inr dis
    have ex (C) (cm:C∈F.erase S) : s.expand (s.contract C)=C := s.expand_contract_compat (reduced C cm)
    have allX : s.expand D'=X := s.expand_contract_of_subset (law S sm).1
    have ax : s.anchor∈D' := (s.anchor_contract X).mpr ((law S sm).1 s.anchor_mem)
    have shrink {A B : Finset ℕ} (sub:A⊆B) : s.contract A⊆s.contract B :=
      fun _ h=>mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    have prop (C) (hC:C∈K') : C⊆D' ∧ C≠D' ∧ 2≤C.card := by
      obtain ⟨B,bm,rfl⟩ := mem_image.mp hC
      have b:=law B (mem_erase.mp bm).2
      exact ⟨shrink b.1,fun eq=>b.2.1 ((ex B bm).symm.trans ((congrArg s.expand eq).trans allX)),
        paired_card s (reduced B bm) (mem_erase.mp bm).1 b.2.2⟩
    have family : Compatible K' := by
      rintro _ pa _ pb
      obtain ⟨A,hA,rfl⟩:=mem_image.mp pa
      obtain ⟨B,hB,rfl⟩:=mem_image.mp pb
      rcases compat A (mem_erase.mp hA).2 B (mem_erase.mp hB).2 with sub|rev|dis
      · exact Or.inl (shrink sub)
      · exact Or.inr (Or.inl (shrink rev))
      · exact Or.inr (Or.inr (dis.mono (s.contract_sub _) (s.contract_sub _)))
    have smaller : K'.card<n := (card_image_le).trans_lt (size ▸ card_erase_lt_of_mem sm)
    obtain ⟨outer⟩:=ih _ smaller D' K' rfl ⟨_,ax⟩ prop family
    have restore : s.extend K'=F := by
      ext C
      change C∈insert S (K'.image s.expand) ↔ _
      constructor
      · intro cm
        rcases mem_insert.mp cm with rfl|im
        · exact sm
        · obtain ⟨_,x,rfl⟩:=mem_image.mp im
          obtain ⟨B,bm,rfl⟩:=mem_image.mp x
          rw [ex B bm];exact (mem_erase.mp bm).2
      · intro cm
        by_cases eq:C=S
        · exact mem_insert.mpr (Or.inl eq)
        · have bm:=mem_erase.mpr ⟨eq,cm⟩
          exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_image_of_mem _ bm,ex C bm⟩)
    obtain ⟨y,yX,yS⟩ := not_subset.mp (show ¬X⊆S from fun v=>(law S sm).2.1 (Subset.antisymm (law S sm).1 v))
    have fresh : y∈D' := mem_sdiff.mpr ⟨yX,fun h=>yS (mem_erase.mp h).2⟩
    have full := outer.grow s ax (s.clean_contract X) few ⟨y,fresh,fun e=>yS (e ▸ s.anchor_mem)⟩
    rw [allX,restore] at full
    exact ⟨full⟩

/-- Empty, singleton, full, and off-domain constraints do not affect the
sample. This is the semantics of `Refinements` on a specified taxon set. -/
noncomputable def essentialEquiv (K : Finset (Finset ℕ)) (D : Finset ℕ) :
    Refinements (essential K D) D ≃ Refinements K D where
  toFun x := ⟨x.val,x.property.1,by
    intro C cm ne sub
    by_cases full:C=D
    · simpa only [full,valid_labels x.property.1] using self_display x.val
    by_cases one:C.card=1
    · obtain ⟨a,rfl⟩:=card_eq_one.mp one
      apply tip_display
      rw [valid_labels x.property.1];exact sub (mem_singleton_self _)
    have many:=card_pos.mpr ne
    exact x.property.2 C (mem_filter.mpr ⟨cm,sub,full,by omega⟩) ne sub⟩
  invFun x := ⟨x.val,x.property.1,fun C cm=>x.property.2 C (mem_filter.mp cm).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem essential_plan (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty) (comp:Compatible K) :
    Nonempty (Plan D (essential K D)) := plan_complete D _ ne
      (fun _ h=>(mem_filter.mp h).2)
      (fun A a B b=>comp A (mem_filter.mp a).1 B (mem_filter.mp b).1)

/-- For any raw compatible clade input, an independently uniform vector of
child resolutions carries the uniform global law and its true Colless score. -/
noncomputable def resolutionPlan (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty) (comp:Compatible K) :=
  Classical.choice (essential_plan K D ne comp)

noncomputable def globalEquiv (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty) (comp:Compatible K)
    (w : ℕ→ℕ) : Config ((resolutionPlan K D ne comp).blocks w) ≃ Refinements K D :=
  ((resolutionPlan K D ne comp).equivalence w).trans (essentialEquiv K D)

theorem globalEquiv_score (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty) (comp:Compatible K)
    (w : ℕ→ℕ) (z:Config ((resolutionPlan K D ne comp).blocks w)) :
    colless w (globalEquiv K D ne comp w z).val=configScore _ z :=
  (resolutionPlan K D ne comp).preserves_score w z

/-- Both subset sums in the paper, quantified on all compatible clade
families and with the left sides averaged over the full labelled topologies. -/
theorem compatible_hierarchy_moments (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty)
    (comp:Compatible K) (w : ℕ→ℕ) :
    let bs := (resolutionPlan K D ne comp).blocks w
    globalMean K D ne w=(bs.map fun b=>subsetMean b.weight b.children).sum ∧
    globalVariance K D ne w=(bs.map fun b=>grouped b.children b.children (subsetNoise b.weight)/N b.children.card).sum := by
  letI := globalFinite K D ne
  let bs := (resolutionPlan K D ne comp).blocks w
  have eq : (fun z:Config bs=>colless w (globalEquiv K D ne comp w z).val)=configScore bs :=
    funext (globalEquiv_score K D ne comp w)
  change average (fun x:Refinements K D=>colless w x.val)=_ ∧ var (fun x:Refinements K D=>colless w x.val)=_
  rw [average_transport (globalEquiv K D ne comp w),var_transport (globalEquiv K D ne comp w),eq]
  exact explicit_hierarchy_moments bs

theorem compatible_hierarchy_count (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty) (comp:Compatible K)
    (w : ℕ→ℕ) : (@Fintype.card (Refinements K D) (globalFinite K D ne):ℚ) =
      (((resolutionPlan K D ne comp).blocks w).map fun b=>N b.children.card).prod := by
  letI:=globalFinite K D ne
  exact (congrArg (fun n:ℕ=>(n:ℚ)) (Fintype.card_congr (globalEquiv K D ne comp w)).symm).trans (count_config _)


/-- The observed hierarchy as an event inside the unrestricted PDA sample. -/
noncomputable def hierarchyEvent (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty) :
    Finset (Refinements ∅ D) := by
  classical
  letI := globalFinite ∅ D ne
  exact univ.filter fun t=>∀ C∈K,C.Nonempty → C⊆D → displays C t.val

noncomputable def hierarchyProbability (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty) : ℚ :=
  (hierarchyEvent K D ne).card / (@Fintype.card (Refinements ∅ D) (globalFinite ∅ D ne):ℚ)

noncomputable def eventEquiv (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty) :
    ↥(hierarchyEvent K D ne) ≃ Refinements K D := by
  classical
  letI:=globalFinite ∅ D ne
  exact {
    toFun := fun x=>⟨x.val.val,x.val.property.1,(mem_filter.mp x.property).2⟩
    invFun := fun y=>⟨⟨y.val,y.property.1,by simp⟩,mem_filter.mpr ⟨mem_univ _,y.property.2⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }

/-- Uniform PDA probability of observing all the required clades. -/
theorem hierarchy_probability (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty)
    (comp:Compatible K) (w : ℕ→ℕ) :
    hierarchyProbability K D ne =
      (((resolutionPlan K D ne comp).blocks w).map fun b=>N b.children.card).prod / N D.card := by
  letI := globalFinite K D ne
  have num : ((hierarchyEvent K D ne).card:ℚ)=@Fintype.card (Refinements K D) (globalFinite K D ne) := by
    exact_mod_cast ((Fintype.card_coe _).symm.trans (Fintype.card_congr (eventEquiv K D ne)))
  have den : (@Fintype.card (Refinements ∅ D) (globalFinite ∅ D ne):ℚ)=N D.card := by
    rw [←mass_state w D (card_pos.mpr ne)]
    letI:=globalFinite ∅ D ne
    unfold mass state
    exact_mod_cast (Fintype.card_congr (refinementEquiv ∅ D w (card_pos.mpr ne))).symm
  rw [hierarchyProbability,num,den,compatible_hierarchy_count K D ne comp w]

end ConditionalColless.Grafting
