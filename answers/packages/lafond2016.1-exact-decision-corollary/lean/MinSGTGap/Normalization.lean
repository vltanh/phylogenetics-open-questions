import MinSGTGap.Restriction

namespace MinSGTGap
variable {A : Type*} [DecidableEq A]

theorem oriented_normalization (address : Sum A Path → Path) (old : Finset A)
    (d : Tree Path) (l r : Tree (Sum A Path)) (hv : Valid (.fork l r))
    (hl : leaves l = old.image Sum.inl) (hr : leaves r = (leaves d).image Sum.inr)
    (hd : DisplaysDummy (.fork l r) d) :
    ∃ t : Tree A, Valid t ∧ leaves t = old ∧
      dlCost address (.fork l r) = dlCost address (.fork (mapLeaves Sum.inl t) (mapLeaves Sum.inr d)) ∧
      (∀ a b c, Displays (.fork l r) (Sum.inl a) (Sum.inl b) (Sum.inl c) ↔ Displays t a b c) := by
  have honlyl : ∀ p : Path, Sum.inr p ∉ leaves l := by
    intro p hp
    rw [hl] at hp
    rcases Finset.mem_image.mp hp with ⟨a,_,heq⟩
    cases heq
  have honlyr : ∀ a : A, Sum.inl a ∉ leaves r := by
    intro a ha
    rw [hr] at ha
    rcases Finset.mem_image.mp ha with ⟨p,_,heq⟩
    cases heq
  rcases onlyLeft_exists l honlyl with ⟨t,rfl⟩
  rcases onlyRight_exists r honlyr with ⟨d',rfl⟩
  have ht : Valid t := valid_of_map Sum.inl t hv.1
  have hleaves : leaves t = old := by
    apply Finset.ext
    intro a
    have hm := congrArg (fun s : Finset (Sum A Path) => Sum.inl a ∈ s) hl
    simpa [leaves_map,Finset.mem_image] using (Iff.of_eq hm)
  rcases hd with ⟨u,hprune,hsame⟩
  have heq : d' = u := by
    simpa only [prune,prune_left,prune_right,Option.some.injEq] using hprune
  subst u
  have htree : SameTree (.fork (mapLeaves Sum.inl t) (mapLeaves Sum.inr d'))
      (.fork (mapLeaves Sum.inl t) (mapLeaves Sum.inr d)) :=
    .fork (sameTree_refl _) (sameTree_map Sum.inr hsame)
  exact ⟨t,ht,hleaves,(sameTree_lca_cost address htree).2,displays_join_left t d'⟩

/-- Every feasible full candidate has the normal-form cost, including
arbitrary child order and arbitrary initial mergers. The dummy input is
interpreted through literal pruning followed by unordered tree equality. -/
theorem candidate_normalization (address : Sum A Path → Path) (old : Finset A)
    (n : ℕ) (u : Tree (Sum A Path)) (a₀ : A) (z₀ : Path)
    (hv : Valid u)
    (hfull : leaves u = old.image Sum.inl ∪ (leaves (dummyTree n)).image Sum.inr)
    (ha : a₀ ∈ old) (hz : z₀ ∈ leaves (dummyTree n))
    (hanc : Anchors u (old.image Sum.inl) ((leaves (dummyTree n)).image Sum.inr)
      (Sum.inl a₀) (Sum.inr z₀))
    (hd : DisplaysDummy u (dummyTree n)) :
    ∃ t : Tree A, Valid t ∧ leaves t = old ∧
      dlCost address u = dlCost address (completedTree n t) ∧
      (∀ a b c, Displays u (Sum.inl a) (Sum.inl b) (Sum.inl c) ↔ Displays t a b c) := by
  have hdis : Disjoint (old.image Sum.inl) ((leaves (dummyTree n)).image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a,_,ha'⟩
    rcases Finset.mem_image.mp hy with ⟨p,_,hp'⟩
    have heq := ha'.trans hp'.symm
    cases heq
  have haa : Sum.inl a₀ ∈ old.image (Sum.inl : A → Sum A Path) := Finset.mem_image.mpr ⟨a₀,ha,rfl⟩
  have hzz : Sum.inr z₀ ∈ (leaves (dummyTree n)).image (Sum.inr : Path → Sum A Path) :=
    Finset.mem_image.mpr ⟨z₀,hz,rfl⟩
  have hsplit := (anchors_iff_rootSplit u _ _ _ _ hv hfull hdis haa hzz).mp hanc
  rcases hsplit with ⟨l,r,rfl,hshape⟩
  rcases hshape with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact oriented_normalization address old (dummyTree n) l r hv hl hr hd
  · have hv' : Valid (.fork r l) := ⟨hv.2.1,hv.1,hv.2.2.symm⟩
    have hd' : DisplaysDummy (.fork r l) (dummyTree n) := by
      rcases hd with ⟨d,hp,hs⟩
      have honlyold : ∀ p : Path, Sum.inr p ∉ leaves r := by
        intro p hm
        rw [hr] at hm
        rcases Finset.mem_image.mp hm with ⟨a,_,heq⟩
        cases heq
      rcases onlyLeft_exists r honlyold with ⟨t,rfl⟩
      refine ⟨d,?_,hs⟩
      cases hpl : prune rightProjection l <;>
        simpa only [prune,prune_left,hpl] using hp
    rcases oriented_normalization address old (dummyTree n) r l hv' hr hl hd' with
      ⟨t,ht,hleaves,hcost,htriples⟩
    refine ⟨t,ht,hleaves,(dlCost_fork_swap address l r).trans hcost,?_⟩
    intro a b c
    exact (displays_fork_swap l r (Sum.inl a) (Sum.inl b) (Sum.inl c)).trans (htriples a b c)

end MinSGTGap
