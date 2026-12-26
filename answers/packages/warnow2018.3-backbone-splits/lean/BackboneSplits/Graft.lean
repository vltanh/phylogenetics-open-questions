module
public import BackboneSplits.Restriction

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α : Type*} [DecidableEq α]
variable {T B : SplitFamily α} {V C s t f e : Finset α} {x a y : α}

lemma grow_mem : y ∈ grow x f s ↔ y ∈ s ∨ y = x ∧ f ⊆ s := by
  by_cases h : f ⊆ s
  · simp [grow,h,or_comm]
  · simp [grow,h]

lemma grow_sub (x : α) (f s : Finset α) : s ⊆ grow x f s :=
  fun _ h => grow_mem.mpr (.inl h)

lemma grow_mono (x : α) (f : Finset α) (h : s ⊆ t) : grow x f s ⊆ grow x f t := by
  intro z hz
  rcases grow_mem.mp hz with hs|⟨rfl,hf⟩
  · exact grow_mem.mpr (.inl (h hs))
  · exact grow_mem.mpr (.inr ⟨rfl,hf.trans h⟩)

lemma grow_cap (h : x ∉ C) (f s : Finset α) : grow x f s ∩ C = s ∩ C := by
  ext y
  by_cases hy : y = x
  · simp [hy,h]
  · simp [grow_mem,hy]

lemma grow_of_away (hy : y ≠ x) : y ∈ grow x f s ↔ y ∈ s := by
  simp [grow_mem,hy]

lemma graft_old (hs : s ∈ T) (x : α) (f : Finset α) : grow x f s ∈ graft T x f :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hs))

lemma graft_edge (T : SplitFamily α) (x : α) (f : Finset α) : f ∈ graft T x f :=
  mem_insert_of_mem (mem_insert_self _ _)

lemma graft_cases (hs : s ∈ graft T x f) :
    s = {x} ∨ s = f ∨ ∃ t ∈ T, grow x f t = s := by
  simpa only [graft,mem_insert,mem_image] using hs

private lemma graft_nested (h : Binary V a T) (hx : x ∉ V) (hf : f ∈ T) :
    Nested (graft T x f) := by
  have hn := binary_nested h
  have hxf : x ∉ f := fun h' => hx (binary_sub h hf h')
  have single (s : Finset α) : {x} ⊆ s ∨ Disjoint ({x}:Finset α) s := by
    by_cases hxs : x ∈ s <;> simp [hxs]
  have old (s : Finset α) (hs : s ∈ T) :
      f ⊆ grow x f s ∨ grow x f s ⊆ f ∨ Disjoint f (grow x f s) := by
    by_cases hh : f ⊆ s
    · exact .inl (hh.trans (grow_sub x f s))
    rw [grow, ite_eq_right hh]
    exact hn _ hf _ hs
  intro u hu v hv
  rcases graft_cases hu with rfl|rfl|⟨s,hs,rfl⟩
  · exact (single v).imp_right Or.inr
  · rcases graft_cases hv with rfl|rfl|⟨s,hs,rfl⟩
    · exact .inr (.inr (by simp [hxf]))
    · exact .inl Subset.rfl
    · exact old _ hs
  rcases graft_cases hv with rfl|rfl|⟨t,ht,rfl⟩
  · exact .inr ((single _).imp_right fun h => h.symm)
  · rcases old _ hs with h1|h2|h3
    · exact .inr (.inl h1)
    · exact .inl h2
    · exact .inr (.inr h3.symm)
  rcases hn _ hs _ ht with h1|h2|h3
  · exact .inl (grow_mono _ _ h1)
  · exact .inr (.inl (grow_mono _ _ h2))
  refine .inr (.inr (disjoint_left.mpr ?_))
  intro z hz hz'
  by_cases he : z = x
  · subst z
    have hp := (grow_mem.mp hz).resolve_left (fun h' => hx (binary_sub h hs h'))
    have hq := (grow_mem.mp hz').resolve_left (fun h' => hx (binary_sub h ht h'))
    obtain ⟨y,hy⟩ := binary_nonempty h hf
    exact disjoint_left.mp h3 (hp.2 hy) (hq.2 hy)
  exact disjoint_left.mp h3 ((grow_of_away he).mp hz) ((grow_of_away he).mp hz')

lemma graft_binary (h : Binary V a T) (hx : x ∉ V) (hf : f ∈ T) :
    Binary (insert x V) a (graft T x f) := by
  have hxf : x ∉ f := fun h' => hx (binary_sub h hf h')
  have hax : a ≠ x := fun he => hx (he ▸ h.1)
  have cap (s : Finset α) (hs : s ∈ T) : grow x f s ∩ V = s := by
    rw [grow_cap hx, inter_eq_left.mpr (binary_sub h hs)]
  have hi : (T.image (grow x f)).card = T.card := by
    apply card_image_iff.mpr
    intro s hs t ht he
    rw [← cap s hs, ← cap t ht, he]
  have hnf : f ∉ T.image (grow x f) := by
    intro h'
    obtain ⟨s,hs,he⟩ := mem_image.mp h'
    have hh := cap _ hs
    rw [he, inter_eq_left.mpr (binary_sub h hf)] at hh
    subst s
    exact hxf (he ▸ (grow_mem.mpr (.inr ⟨rfl,Subset.rfl⟩) : x ∈ grow x f f))
  have hnx : {x} ∉ insert f (T.image (grow x f)) := by
    intro he
    rcases mem_insert.mp he with he | h'
    · exact hxf (he ▸ mem_singleton_self _)
    obtain ⟨s,hs,he⟩ := mem_image.mp h'
    have hh := cap _ hs
    rw [he] at hh
    have hn := binary_nonempty h hs
    exact hn.ne_empty (by rw [← hh]; simp [hx])
  refine ⟨mem_insert_of_mem h.1,h.2.1.trans (card_le_card (subset_insert _ _)),?_,?_,?_,
    graft_nested h hx hf,?_⟩
  · intro u hu
    rcases graft_cases hu with rfl|rfl|⟨s,hs,rfl⟩
    · simp [hax]
    · exact ⟨binary_nonempty h hf,(binary_sub h hf).trans (subset_insert _ _),binary_no h hf⟩
    refine ⟨(binary_nonempty h hs).mono (grow_sub x f s),?_,
      fun ha => binary_no h hs ((grow_of_away hax).mp ha)⟩
    intro z hz
    exact mem_insert.mpr ((grow_mem.mp hz).elim
      (fun h' => .inr (binary_sub h hs h')) (fun h' => .inl h'.1))
  · intro y hy hya
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_insert_self _ _
    have ht := h.2.2.2.1 _ hy hya
    by_cases he : f ⊆ {y}
    · have he' := (subset_singleton_iff.mp he).resolve_left (binary_nonempty h hf).ne_empty
      rw [← he']
      exact graft_edge _ _ _
    simpa only [grow, ite_eq_right he] using graft_old ht x f
  · have hsub : f ⊆ V.erase a := fun z hz =>
      mem_erase.mpr ⟨fun he => binary_no h hf (he ▸ hz), binary_sub h hf hz⟩
    rw [erase_insert_of_ne hax.symm]
    simpa only [grow, ite_eq_left hsub] using graft_old h.2.2.2.2.1 x f
  · unfold graft
    rw [card_insert_of_notMem hnx, card_insert_of_notMem hnf, hi, binary_size h,
      card_insert_of_notMem hx]
    have := h.2.1
    omega

lemma graft_trace (hx : x ∉ C) (hf : f ∈ T) :
    traceOn (graft T x f) C = traceOn T C := by
  ext e
  rw [trace_mem,trace_mem]
  constructor
  · rintro ⟨hn,s,hs,rfl⟩
    rcases graft_cases hs with rfl|rfl|⟨t,ht,rfl⟩
    · simp [hx] at hn
    · exact ⟨hn,_,hf,rfl⟩
    · exact ⟨hn,t,ht,(grow_cap hx _ _).symm⟩
  rintro ⟨hn,s,hs,rfl⟩
  exact ⟨hn,_,graft_old hs x f,grow_cap hx _ _⟩

lemma graft_preserve (hx : x ∉ C) (hy : y ≠ x) (f : Finset α)
    (hh : Attaches T C y e) : Attaches (graft T x f) C y e := by
  obtain ⟨hn,u,hu,v,hv,rfl,hv',hyu,hyv⟩ := hh
  exact ⟨hn,_,graft_old hu x f,_,graft_old hv x f,grow_cap hx _ _,
    (grow_cap hx _ _).trans hv',(grow_of_away hy).mpr hyu,mt (grow_of_away hy).mp hyv⟩

lemma graft_attach (hx : x ∉ V) (hc : C ⊆ V) (hfv : f ⊆ V)
    (hf : f ∈ T) (he : (f ∩ C).Nonempty) : Attaches (graft T x f) C x (f ∩ C) :=
  ⟨he,_,graft_old hf x f,_,graft_edge T x f,grow_cap (fun h => hx (hc h)) _ _,rfl,
    grow_mem.mpr (.inr ⟨rfl,Subset.rfl⟩),fun h => hx (hfv h)⟩

end BackboneSplitsProof
