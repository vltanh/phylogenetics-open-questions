module
public import BackboneSplits.ConstructionDefs

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset

variable {α : Type*} [DecidableEq α]
variable {T B : SplitFamily α} {V C S e f s t : Finset α} {x a : α}

lemma binary_nonempty (h : Binary V a T) (hs : s ∈ T) : s.Nonempty := (h.2.2.1 s hs).1
lemma binary_sub (h : Binary V a T) (hs : s ∈ T) : s ⊆ V := (h.2.2.1 s hs).2.1
lemma binary_no (h : Binary V a T) (hs : s ∈ T) : a ∉ s := (h.2.2.1 s hs).2.2
lemma binary_nested (h : Binary V a T) : Nested T := h.2.2.2.2.2.1
lemma binary_size (h : Binary V a T) : T.card = 2*V.card-3 := h.2.2.2.2.2.2

lemma trace_mem : e ∈ traceOn T C ↔ e.Nonempty ∧ ∃ s ∈ T, s ∩ C = e := by
  simp [traceOn]

lemma trace_nested (h : Nested T) : Nested (traceOn T C) := by
  intro e he f hf
  obtain ⟨_,s,hs,rfl⟩ := trace_mem.mp he
  obtain ⟨_,t,ht,rfl⟩ := trace_mem.mp hf
  rcases h s hs t ht with hst|hts|hd
  · exact .inl (inter_subset_inter hst Subset.rfl)
  · exact .inr (.inl (inter_subset_inter hts Subset.rfl))
  · exact .inr (.inr (hd.mono inter_subset_left inter_subset_left))

lemma trace_binary (h : Binary V a T) : restrict V C a T = traceOn T C := by
  unfold BackboneSplits.restrict traceOn
  congr 1
  exact image_congr fun s hs => by simp [restrictSplit,binary_no h hs]

lemma trace_id (h : Binary C a T) : traceOn T C = T := by
  ext s
  rw [trace_mem]
  constructor
  · rintro ⟨_,t,ht,rfl⟩
    rwa [inter_eq_left.mpr (binary_sub h ht)]
  · exact fun hs => ⟨binary_nonempty h hs,s,hs,inter_eq_left.mpr (binary_sub h hs)⟩

lemma trace_twice (h : S ⊆ C) : traceOn (traceOn T C) S = traceOn T S := by
  ext e
  rw [trace_mem,trace_mem]
  have hi (s : Finset α) : s ∩ C ∩ S = s ∩ S := by rw [inter_assoc,inter_eq_right.mpr h]
  constructor
  · rintro ⟨he,u,hu,hue⟩
    obtain ⟨_,t,ht,rfl⟩ := trace_mem.mp hu
    exact ⟨he,t,ht,by rwa [hi] at hue⟩
  · rintro ⟨he,t,ht,rfl⟩
    exact ⟨he,t ∩ C, trace_mem.mpr
      ⟨he.mono (inter_subset_inter Subset.rfl h),t,ht,rfl⟩,hi t⟩

lemma attach_positive (h : Nested T) (hf : Attaches T C x f)
    (hs : s ∈ T) (hx : x ∈ s) : f ⊆ s ∩ C ∨ s ∩ C ⊆ f := by
  obtain ⟨_,u,hu,_,_,rfl,_,hx',_⟩ := hf
  rcases h u hu s hs with hus|hsu|hd
  · exact .inl (inter_subset_inter hus Subset.rfl)
  · exact .inr (inter_subset_inter hsu Subset.rfl)
  · exact False.elim (disjoint_left.mp hd hx' hx)

lemma lift_pos (h : Nested T) (hf : Attaches T C x f)
    (hs : s ∈ T) (hp : (s ∩ C).Nonempty) (hx : x ∈ s) : f ⊆ s ∩ C := by
  have hh := attach_positive h hf hs hx
  obtain ⟨_,u,hu,v,hv,rfl,hv',hx',hxv⟩ := hf
  rcases hh with hh|hh
  · exact hh
  obtain ⟨z,hz⟩ := hp
  have hzv : z ∈ v := (mem_inter.mp (show z ∈ v ∩ C by rw [hv']; exact hh hz)).1
  rcases h v hv s hs with hvS|hsV|hd
  · rw [← hv']
    exact inter_subset_inter hvS Subset.rfl
  · exact False.elim (hxv (hsV hx))
  · exact False.elim (disjoint_left.mp hd hzv (mem_inter.mp hz).1)

lemma lift_neg (h : Nested T) (hf : Attaches T C x f)
    (hs : s ∈ T) (hx : x ∉ s) : ¬ f ⊂ s ∩ C := by
  obtain ⟨hn,u,hu,_,_,rfl,_,hx',_⟩ := hf
  intro hh
  obtain ⟨z,hz⟩ := hn
  have hzs := (mem_inter.mp (hh.1 hz)).1
  rcases h u hu s hs with hus|hsu|hd
  · exact hx (hus hx')
  · exact hh.2 (inter_subset_inter hsu Subset.rfl)
  · exact disjoint_left.mp hd (mem_inter.mp hz).1 hzs

lemma attach_unique (h : Nested T) (he : Attaches T C x e)
    (hf : Attaches T C x f) : e = f := by
  obtain ⟨hn,u,hu,v,hv,rfl,hv',hx,hx'⟩ := he
  have h₁ := lift_pos h hf hu hn hx
  have h₂ := lift_neg h hf hv hx'
  rw [hv'] at h₂
  exact (by_contra fun hne => h₂ (Finset.ssubset_iff_subset_ne.mpr ⟨h₁, Ne.symm hne⟩))

lemma attach_trace (he : Attaches T C x e) : e ∈ traceOn T C := by
  obtain ⟨hn,s,hs,_,_,he,_⟩ := he
  exact trace_mem.mpr ⟨hn,s,hs,he⟩

lemma hanging_same (h : Nested T) (he : Attaches T C x e)
    (hs : s ∈ T) (hc : s ∩ C = ∅) (hx : x ∈ s) {y : α} (hy : y ∈ s) :
    Attaches T C y e := by
  obtain ⟨hn,u,hu,v,hv,hu',hv',hx',hxv⟩ := he
  have ht (t : Finset α) (he : t ∩ C = e) : ¬ t ⊆ s := by
    intro ht
    obtain ⟨z,hz⟩ := hn
    rw [← he] at hz
    have hzs := inter_subset_inter ht (Subset.rfl : C ⊆ C) hz
    simp [hc] at hzs
  refine ⟨hn,u,hu,v,hv,hu',hv',?_,?_⟩
  · rcases h s hs u hu with hsu|hus|hd
    · exact hsu hy
    · exact False.elim (ht u hu' hus)
    · exact False.elim (disjoint_left.mp hd hx hx')
  · rcases h s hs v hv with hsv|hvs|hd
    · exact False.elim (hxv (hsv hx))
    · exact False.elim (ht v hv' hvs)
    · exact disjoint_left.mp hd hy

end BackboneSplitsProof
