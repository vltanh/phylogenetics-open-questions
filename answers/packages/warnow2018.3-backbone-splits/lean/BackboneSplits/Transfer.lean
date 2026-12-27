module
public import BackboneSplits.Realization

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α : Type*} [DecidableEq α]
variable {T B : SplitFamily α} {V C s e f : Finset α} {x a : α}
variable {A : α → SplitFamily α} {F : α → Finset α}

lemma candidate_mem : s ∈ candidates V C B A ↔ s ⊆ V ∧ IsCandidate V C B A s := by
  classical
  simp [candidates]

lemma twig_empty (hs : s ⊆ Hanging V C A e) : s ∩ C = ∅ :=
  eq_empty_of_forall_notMem fun _ hz =>
    (mem_sdiff.mp (mem_filter.mp (hs (mem_inter.mp hz).1)).1).2 (mem_inter.mp hz).2

lemma lift_info (hs : s ∈ candidates V C B A) (hn : (s ∩ C).Nonempty) :
    s ∩ C ∈ B ∧ (∀ y ∈ V \ C, y ∈ s → Positive A y (s ∩ C)) ∧
      ∀ y ∈ V \ C, y ∉ s → Negative A y (s ∩ C) := by
  obtain ⟨_,_,e,he,h|h⟩ := candidate_mem.mp hs
  · rw [h.1]
    exact ⟨he,h.2⟩
  · exact False.elim (hn.ne_empty (twig_empty h))

lemma both_hull : Positive A x e ∧ Negative A x e ↔ Hull (A x) e := by
  constructor
  · rintro ⟨⟨f,hf,hfe⟩,g,hg,hge⟩
    by_cases h : e ∈ A x
    · exact .inl h
    refine .inr ⟨f,hf,g,hg,Finset.ssubset_iff_subset_ne.mpr
      ⟨hfe, fun he => h (he ▸ hf)⟩,fun h' => hge ?_⟩
    exact Finset.ssubset_iff_subset_ne.mpr ⟨h',fun he => h (he ▸ hg)⟩
  · rintro (h | ⟨f,hf,g,hg,hfe,hge⟩)
    · exact ⟨⟨e,h,Subset.rfl⟩,e,h,fun he => he.2 Subset.rfl⟩
    · exact ⟨⟨f,hf,hfe.1⟩,g,hg,fun he => hge he.1⟩

lemma hull_lift (hB : Binary C a B) (hA : ValidChoices V C B A) (hx : x ∈ V \ C)
    (hf : f ∈ B) (h : Hull (A x) f) (he : e ∈ B) :
    (f ⊆ e → Positive A x e) ∧ (¬ f ⊂ e → Negative A x e) := by
  rcases h with h|⟨u,hu,v,hv,huf,hvf⟩
  · exact ⟨fun h' => ⟨_,h,h'⟩,fun h' => ⟨_,h,h'⟩⟩
  refine ⟨fun h' => ⟨_,hu,huf.1.trans h'⟩,?_⟩
  intro h'
  by_cases h : u ⊂ e
  · refine ⟨_,hv,fun hh => ?_⟩
    rcases binary_nested hB _ hf _ he with hfe|hef|hd
    · exact h' ⟨hfe,fun hef => hvf (hh.1.trans hef)⟩
    · exact hvf (hh.1.trans hef)
    obtain ⟨z,hz⟩ := binary_nonempty hB ((hA.2 x hx).2 hu)
    exact disjoint_left.mp hd (huf.1 hz) (h.1 hz)
  · exact ⟨_,hu,h⟩

lemma restricted_equal (hB : Binary C a B) (hA : ValidChoices V C B A)
    (hT : Binary V a T) (hX : T ⊆ candidates V C B A) : traceOn T C = B := by
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨hn,s,hs,rfl⟩ := trace_mem.mp he
    exact (lift_info (hX hs) hn).1
  · rw [binary_size hB,binary_size (binary_restrict hT hA.1 hB.1 hB.2.1)]

lemma in_hull (hX : T ⊆ candidates V C B A) (hx : x ∈ V \ C)
    (hf : Attaches T C x f) : Hull (A x) f := by
  obtain ⟨hn,s,hs,t,ht,rfl,ht',hxs,hxt⟩ := hf
  have hnt : (t ∩ C).Nonempty := ht'.symm ▸ hn
  have h := (lift_info (hX ht) hnt).2.2 _ hx hxt
  rw [ht'] at h
  exact both_hull.mp ⟨(lift_info (hX hs) hn).2.1 _ hx hxs,h⟩

lemma extends_subset (hB : Binary C a B) (hA : ValidChoices V C B A)
    (hT : Extends V C a B T F) (hF : ∀ y ∈ V \ C, F y ∈ B ∧ Hull (A y) (F y))
    (hsingle : Singletons T C ∨ ∀ y ∈ V \ C, F y ∈ A y) :
    T ⊆ candidates V C B A := by
  intro s hs
  have hn := binary_nonempty hT.1 hs
  have hv := binary_sub hT.1 hs
  refine candidate_mem.mpr ⟨hv,hn,?_⟩
  by_cases he : (s ∩ C).Nonempty
  · have hbc : s ∩ C ∈ B := hT.2.1 ▸ (trace_mem.mpr ⟨he,s,hs,rfl⟩ : s ∩ C ∈ traceOn T C)
    refine ⟨_,hbc,.inl ⟨rfl,?_,?_⟩⟩
    · intro y hy hys
      exact (hull_lift hB hA hy (hF _ hy).1 (hF _ hy).2 hbc).1
        (lift_pos (binary_nested hT.1) (hT.2.2 _ hy) hs he hys)
    · intro y hy hys
      exact (hull_lift hB hA hy (hF _ hy).1 (hF _ hy).2 hbc).2
        (lift_neg (binary_nested hT.1) (hT.2.2 _ hy) hs hys)
  obtain ⟨y,hy⟩ := hn
  have out (z : α) (hz : z ∈ s) : z ∈ V \ C :=
    mem_sdiff.mpr ⟨hv hz,fun h => he ⟨z,mem_inter.mpr ⟨hz,h⟩⟩⟩
  have h0 := not_nonempty_iff_eq_empty.mp he
  rcases hsingle with h|h
  · obtain ⟨w,rfl⟩ := h _ hs h0
    obtain rfl := mem_singleton.mp hy
    obtain ⟨g,hg⟩ := (hA.2 _ (out _ hy)).1
    exact ⟨_,(hA.2 _ (out _ hy)).2 hg,.inr
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨out _ hy,hg⟩))⟩
  refine ⟨_,(hF _ (out _ hy)).1,.inr ?_⟩
  intro z hz
  have hsame := hanging_same (binary_nested hT.1) (hT.2.2 _ (out _ hy)) hs h0 hy hz
  have heq := attach_unique (binary_nested hT.1) hsame (hT.2.2 _ (out _ hz))
  exact mem_filter.mpr ⟨out _ hz, heq.symm ▸ h _ (out _ hz)⟩

lemma admitted_subset (hB : Binary C a B) (hA : ValidChoices V C B A)
    (hT : Admissible V C a B A T) : T ⊆ candidates V C B A := by
  choose! F hf hattach using hT.2.2
  have hr := hT.2.1
  rw [trace_binary hT.1] at hr
  exact extends_subset hB hA ⟨hT.1,hr,hattach⟩
    (fun y hy => ⟨(hA.2 _ hy).2 (hf y hy),.inl (hf _ hy)⟩) (.inr hf)

lemma admissible_of_extends (hT : Extends V C a B T F)
    (hF : ∀ y ∈ V \ C, F y ∈ A y) : Admissible V C a B A T :=
  ⟨hT.1,(trace_binary hT.1).trans hT.2.1,fun _ hy => ⟨_,hF _ hy,hT.2.2 _ hy⟩⟩

lemma realize_candidate (hB : Binary C a B) (hA : ValidChoices V C B A)
    (hs : s ∈ candidates V C B A) : ∃ T, Admissible V C a B A T ∧ s ∈ T := by
  obtain ⟨hv,hn,e,he,h|h⟩ := candidate_mem.mp hs
  · obtain ⟨rfl,hp,hm⟩ := h
    have hf (y : α) (hy : y ∈ V \ C) : ∃ f ∈ A y,
        (y ∈ s → f ⊆ s ∩ C) ∧ (y ∉ s → ¬ f ⊂ s ∩ C) := by
      by_cases hys : y ∈ s
      · obtain ⟨f,hf,hf'⟩ := hp _ hy hys
        exact ⟨_,hf,fun _ => hf',fun h => False.elim (h hys)⟩
      obtain ⟨f,hf,hf'⟩ := hm _ hy hys
      exact ⟨_,hf,fun h => False.elim (hys h),fun _ => hf'⟩
    choose! F hF hh using hf
    obtain ⟨T,hT,_,hs'⟩ := realize_lift hB hA.1 (fun y hy => (hA.2 _ hy).2 (hF _ hy))
      hv he (fun y hy => (hh y hy).1) (fun y hy => (hh y hy).2)
    exact ⟨_,admissible_of_extends hT hF,hs'⟩
  have hf (y : α) (hy : y ∈ V \ C) : ∃ f ∈ A y, y ∈ s → f = e := by
    by_cases hys : y ∈ s
    · exact ⟨e,(mem_filter.mp (h hys)).2,fun _ => rfl⟩
    obtain ⟨f,hf⟩ := (hA.2 _ hy).1
    exact ⟨_,hf,fun h => False.elim (hys h)⟩
  choose! F hF hh using hf
  have out : s ⊆ V \ C := fun _ hy => (mem_filter.mp (h hy)).1
  obtain ⟨T,hT,hs'⟩ := realize_hanging hB hA.1 (fun y hy => (hA.2 _ hy).2 (hF _ hy))
    out hn (fun y hy => hh _ (out hy) hy)
  exact ⟨_,admissible_of_extends hT hF,hs'⟩

end BackboneSplitsProof
