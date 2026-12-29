module

public import StrictSupernetwork.Internal

@[expose] public section

namespace StrictSupernetwork

variable {α : Type*} [DecidableEq α] {U V : Finset α} {p q : Split α}
  {T : InputTree α} {P : List (InputTree α)}

theorem restrict_full (f : FullOn U p) (b : V ⊆ U) :
    FullOn V (restrict p V) := by
  change p.1 ∩ V ∪ p.2 ∩ V = V
  rw [← Finset.union_inter_distrib_right]
  exact Finset.inter_eq_right.mpr (b.trans f.symm.subset)

theorem valid_restriction (hp : ValidSplit p) (h : Relevant T p) :
    ValidSplit (restrict p T.taxa) :=
  ⟨h.1,h.2,hp.2.2.mono Finset.inter_subset_left Finset.inter_subset_left⟩

theorem local_edges (p x : Split α) (V : Finset α) :
    x ∈ localEdges V p ↔ ValidSplit (restrict p V) ∧ x = restrict p V := by
  unfold localEdges
  split <;> simp_all

theorem local_supported (p q : Split α) (T : InputTree α) (hp : ValidSplit p) (hq : ValidSplit q) :
    Supported (localTree p q T) p ∧ Supported (localTree p q T) q := by
  constructor
  · intro h
    refine ⟨restrict p T.taxa,?_,same_refl _⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      ((local_edges _ _ _).mpr ⟨valid_restriction hp h,rfl⟩))
  · intro h
    refine ⟨restrict q T.taxa,?_,same_refl _⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      ((local_edges _ _ _).mpr ⟨valid_restriction hq h,rfl⟩))

theorem local_encoding (U : Finset α) (p q : Split α) (T : InputTree α)
    (hT : NoSingletonDomain T) (b : T.taxa ⊆ U) (fp : FullOn U p) (fq : FullOn U q)
    (h : Compatible (restrict p T.taxa) (restrict q T.taxa)) :
    TreeEncoding (localTree p q T) := by
  let S := (localTree p q T).splits
  have cases (x : Split α) (hx : x ∈ S) :
      (ValidSplit (restrict p T.taxa) ∧ x = restrict p T.taxa) ∨
      (ValidSplit (restrict q T.taxa) ∧ x = restrict q T.taxa) ∨
      ∃ i ∈ T.taxa, ({i},T.taxa.erase i) = x := by
    simpa only [S,localTree,Finset.mem_union,local_edges,pendantSplits,
      Finset.mem_image,or_assoc] using hx
  have good (x : Split α) (hx : x ∈ S) : ValidSplit x ∧ FullOn T.taxa x := by
    rcases cases x hx with ⟨hp,rfl⟩|⟨hq,rfl⟩|⟨i,hi,rfl⟩
    · exact ⟨hp,restrict_full fp b⟩
    · exact ⟨hq,restrict_full fq b⟩
    · exact pendant_valid _ _ hi (hT _ hi)
  refine ⟨good,?_,?_⟩
  · intro x hx y hy
    rcases cases x hx with ⟨hp,rfl⟩|⟨hq,rfl⟩|⟨i,hi,rfl⟩
    · rcases cases y hy with ⟨_,rfl⟩|⟨_,rfl⟩|⟨j,_,rfl⟩
      · exact .inr (.inl hp.2.2)
      · exact h
      · exact compatible_pendant _ hp _ _
    · rcases cases y hy with ⟨_,rfl⟩|⟨_,rfl⟩|⟨j,_,rfl⟩
      · exact compatible_symm _ _ h
      · exact .inr (.inl hq.2.2)
      · exact compatible_pendant _ hq _ _
    · exact compatible_symm _ _ (compatible_pendant _ (good y hy).1 _ _)
  · intro i hi
    exact ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩),same_refl _⟩

theorem exact_coverage (U : Finset α) (P : List (InputTree α))
    (hP : ∀ T ∈ P, NoSingletonDomain T ∧ T.taxa ⊆ U) :
    FourCellCoverage U P ↔ FilterGuarantee U P := by
  constructor
  · intro hc Q he ht p q hp fp hq fq hs hu
    have hc' : FourCellCoverage U Q := by
      intro x y hx fx hy fy bad
      obtain ⟨T,hT,k⟩ := hc x y hx fx hy fy bad
      have hm : T.taxa ∈ Q.map InputTree.taxa := he.symm ▸ List.mem_map_of_mem hT
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp hm
      exact ⟨t,ht,by rw [eq]; exact k⟩
    exact four_cell_coverage_suffices U Q hc' ht _ _ hp fp hq fq hs hu
  · intro hg p q hp fp hq fq bad
    by_contra! all
    apply bad (hg (P.map (localTree p q)) _ _ p q hp fp hq fq _ _)
    · simp [Function.comp_def,localTree]
    · intro T ht
      obtain ⟨t,h0,rfl⟩ := List.mem_map.mp ht
      exact local_encoding U _ _ _ (hP t h0).1 (hP t h0).2 fp fq (all t h0)
    · intro T ht
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
      exact (local_supported _ _ t hp hq).1
    · intro T ht
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
      exact (local_supported _ _ t hp hq).2

theorem Displays.change (h : Displays T p) (e : SameSplit p q) : Displays T q := by
  rcases e with rfl|rfl
  · exact h
  · obtain ⟨x,hx,hp⟩ := h
    exact ⟨flip x,hx.change (.inr rfl),hp.2,hp.1⟩

theorem display_rule (T : InputTree α) (ht : TreeEncoding T) (p q : Split α)
    (hp : Displays T p) (hq : Displays T q) (hz : RawZ p q) :
    Displays T (zFirst p q) ∧ Displays T (zSecond p q) := by
  obtain ⟨a,ha,hpa⟩ := hp
  obtain ⟨b,hb,hqb⟩ := hq
  obtain ⟨⟨x,hx⟩,_,⟨y,hy⟩,⟨z,hz⟩⟩ := hz
  obtain ⟨xa,xc⟩ := Finset.mem_inter.mp hx
  obtain ⟨yb,yc⟩ := Finset.mem_inter.mp hy
  obtain ⟨zb,zd⟩ := Finset.mem_inter.mp hz
  have sep : Disjoint a.1 b.2 := by
    rcases tree_encoding_compatible_occurrences T ht _ _ ha hb with h|h|h|h
    · exact False.elim (Finset.disjoint_left.mp h (hpa.1 xa) (hqb.1 xc))
    · exact h
    · exact False.elim (Finset.disjoint_left.mp h (hpa.2 yb) (hqb.1 yc))
    · exact False.elim (Finset.disjoint_left.mp h (hpa.2 zb) (hqb.2 zd))
  have eq : support a = support b := (ha.full ht).2.trans (hb.full ht).2.symm
  refine ⟨⟨a,ha,hpa.1,Finset.union_subset hpa.2 ?_⟩,⟨b,hb,Finset.union_subset ?_ hqb.1,hqb.2⟩⟩
  · intro v hv
    have hmem : v ∈ support a := eq.symm ▸ Finset.mem_union_right b.1 (hqb.2 hv)
    exact (Finset.mem_union.mp hmem).resolve_left (fun h => Finset.disjoint_left.mp sep h (hqb.2 hv))
  · intro v hv
    have hmem : v ∈ support b := eq ▸ Finset.mem_union_left a.2 (hpa.1 hv)
    exact (Finset.mem_union.mp hmem).resolve_right (Finset.disjoint_left.mp sep (hpa.1 hv))

theorem display_trace (T : InputTree α) (ht : TreeEncoding T) (s : List (Split α))
    (ms : List (Move α)) (hs : ∀ p, Contains s p → Displays T p) (hm : ValidTrace s ms) :
    ∀ p, Contains (runTrace s ms) p → Displays T p := by
  induction ms generalizing s with
  | nil => exact hs
  | cons m ms ih =>
    obtain ⟨hm,hn⟩ := hm
    apply ih _ _ hn
    intro p hp
    obtain ⟨hf,hl⟩ := display_rule T ht _ _ (hs _ hm.present.1) (hs _ hm.present.2)
      hm.rule.2.2.2.2.1
    rcases hm.cases_after hp with e|e|e
    · exact hs _ e
    · exact hf.change e.symm
    · exact hl.change e.symm

theorem common_tree (T : InputTree α) (ht : TreeEncoding T) (P : List (InputTree α))
    (s : List (Split α)) (ms : List (Move α))
    (hd : ∀ t ∈ P, ∀ p, Occurs t p → Displays T p)
    (hi : InitialEncoding P s) (hm : ValidTrace s ms)
    (p : Split α) (hp : OutputOccurs T.taxa (runTrace s ms) p) : Occurs T p := by
  rcases hp with ⟨q,hq,fq,eq⟩|⟨q,hq,eq⟩
  · have hs (x : Split α) (a : Contains s x) : Displays T x := by
      obtain ⟨y,hy,e⟩ := a
      obtain ⟨t,ht,h⟩ := hi.1 y hy
      exact hd t ht _ (h.change e.symm)
    obtain ⟨y,hy,ex⟩ := display_trace T ht s ms hs hm q ⟨q,hq,same_refl _⟩
    obtain ⟨v,f⟩ := hy.full ht
    have k := ex.eq_of_full v (f.trans fq.symm).subset
    exact hy.change (k ▸ eq.symm)
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    exact (ht.2.2 x hx).change eq.symm

end StrictSupernetwork
