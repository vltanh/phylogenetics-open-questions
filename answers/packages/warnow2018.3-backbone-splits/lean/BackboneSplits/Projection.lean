module
public import BackboneSplits.Graft

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset

variable {α : Type*} [DecidableEq α]
variable {T B : SplitFamily α} {C S d e f s : Finset α} {x a b z : α}

lemma oriented_mem (hz : z ∈ S) (hS : S ⊆ C) :
    z ∈ restrictSplit C S b s ↔ (z ∈ s ↔ b ∉ s) := by
  by_cases h : b ∈ s <;> simp [restrictSplit,h,hz,hS hz]

lemma reorient_twice (hS : S ⊆ C) (hb : b ∈ S) (x : α) (s : Finset α) :
    restrictSplit (insert x C) (insert x S) b s ∩ S = restrictSplit C S b (s ∩ C) := by
  ext z
  by_cases hz : z ∈ S
  · rw [mem_inter,oriented_mem (mem_insert_of_mem hz) (insert_subset_insert x hS),
      oriented_mem hz hS]
    simp [hz,hS hz,hS hb]
  · simp [restrictSplit,hz]

lemma orientation_agrees (hS : S ⊆ C) (hz : z ∈ S) (b x : α) (s : Finset α) :
    let r := restrictSplit (insert x C) (insert x S) b s
    (x ∈ r ↔ z ∈ r ∩ S) ↔ (x ∈ s ↔ z ∈ s) := by
  dsimp
  rw [mem_inter, oriented_mem (mem_insert_self _ _) (insert_subset_insert x hS),
    oriented_mem (mem_insert_of_mem hz) (insert_subset_insert x hS)]
  tauto

lemma at_position (hn : Nested T) (ht : traceOn T C = B) (hf : Attaches T C x f)
    (he : e ∈ B) (hz : z ∈ C) :
    towards z e f ↔ ∃ s ∈ T, s ∩ C = e ∧ (x ∈ s ↔ z ∈ s) := by
  rw [← ht] at he
  obtain ⟨hen,u,hu,heu⟩ := trace_mem.mp he
  have hz' (s : Finset α) (h : s ∩ C = e) : z ∈ s ↔ z ∈ e := by
    rw [← h]
    simp [hz]
  constructor
  · intro h
    by_cases hfe : f = e
    · subst f
      obtain ⟨_,s,hs,t,ht',hs',ht'',hxs,hxt⟩ := hf
      by_cases hze : z ∈ e
      · exact ⟨_,hs,hs',iff_of_true hxs ((hz' _ hs').mpr hze)⟩
      · exact ⟨_,ht',ht'',iff_of_false hxt (mt (hz' _ ht'').mp hze)⟩
    refine ⟨_,hu,heu,?_⟩
    rw [hz' u heu]
    by_cases hze : z ∈ e
    · rw [towards,ite_eq_left hze] at h
      refine iff_of_true (by_contra (fun hxu => ?_)) hze
      have hh := lift_neg hn hf hu hxu
      rw [heu] at hh
      exact hh (Finset.ssubset_iff_subset_ne.mpr ⟨h,hfe⟩)
    rw [towards,ite_eq_right hze] at h
    refine iff_of_false (fun hxu => ?_) hze
    have hh := lift_pos hn hf hu (heu.symm ▸ hen) hxu
    rw [heu] at hh
    exact h (Finset.ssubset_iff_subset_ne.mpr ⟨hh,hfe⟩)
  · rintro ⟨s,hs,rfl,hx⟩
    simp only [towards,← hz' _ rfl,← hx]
    split
    · exact lift_pos hn hf hs hen (by assumption)
    · exact lift_neg hn hf hs (by assumption)

lemma sign_projection (hS : S ⊆ C) (hb : b ∈ S) (hz : z ∈ S) (hd : d.Nonempty)
    (hn : Nested T) (ht : traceOn T C = B) (hf : Attaches T C x f) :
    (∃ e ∈ B, restrictSplit C S b e = d ∧ towards z e f) ↔
      ∃ s ∈ BackboneSplits.restrict (insert x C) (insert x S) b T,
        s ∩ S = d ∧ (x ∈ s ↔ z ∈ d) := by
  constructor
  · rintro ⟨e,he,rfl,hpos⟩
    obtain ⟨s,hs,rfl,hxs⟩ := (at_position hn ht hf he (hS hz)).mp hpos
    have hd' := reorient_twice hS hb x s
    rw [← hd'] at hd ⊢
    exact ⟨_,mem_erase.mpr ⟨(hd.mono inter_subset_left).ne_empty,mem_image_of_mem _ hs⟩,
      rfl,(orientation_agrees hS hz b x s).mpr hxs⟩
  · rintro ⟨s,hs,rfl,hxs⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_erase.mp hs).2
    have hd' := reorient_twice hS hb x u
    have hne : (u ∩ C).Nonempty := by
      by_contra h
      rw [hd', not_nonempty_iff_eq_empty.mp h] at hd
      simp [restrictSplit] at hd
    have he : u ∩ C ∈ B := ht ▸ (trace_mem.mpr ⟨hne,u,hu,rfl⟩ : u ∩ C ∈ traceOn T C)
    exact ⟨_,he,hd'.symm,(at_position hn ht hf he (hS hz)).mpr
      ⟨u,hu,rfl,(orientation_agrees hS hz b x u).mp hxs⟩⟩

lemma projection_criterion (hB : Binary C a B) (hS : S ⊆ C)
    (hx : x ∉ C) (hb : b ∈ S) (hz : z ∈ d) (hzS : z ∈ S) (hbd : b ∉ d)
    (hf : f ∈ B) :
    ProjectsTo C S a b x B f d ↔
    (∃ e ∈ B, restrictSplit C S b e = d ∧ towards z e f) ∧
    (∃ e ∈ B, restrictSplit C S b e = d ∧ towards b e f) := by
  have hd : d.Nonempty := ⟨_,hz⟩
  constructor
  · rintro ⟨T,hT,ht,ha,_,s,hs,t,ht',hs',ht'',hxs,hxt⟩
    rw [trace_binary hT] at ht
    exact ⟨(sign_projection hS hb hzS hd (binary_nested hT) ht ha).mpr
        ⟨_,hs,hs',iff_of_true hxs hz⟩,
      (sign_projection hS hb hb hd (binary_nested hT) ht ha).mpr
        ⟨_,ht',ht'',iff_of_false hxt hbd⟩⟩
  · rintro ⟨h₁,h₂⟩
    have hT := graft_binary hB hx hf
    have ht := (graft_trace hx hf).trans (trace_id hB)
    have hcap := inter_eq_left.mpr (binary_sub hB hf)
    have ha := graft_attach hx Subset.rfl (binary_sub hB hf) hf
      (hcap.symm ▸ binary_nonempty hB hf)
    rw [hcap] at ha
    obtain ⟨s,hs,hs',hsx⟩ := (sign_projection hS hb hzS hd (binary_nested hT) ht ha).mp h₁
    obtain ⟨t,ht',ht'',htx⟩ := (sign_projection hS hb hb hd (binary_nested hT) ht ha).mp h₂
    exact ⟨_,hT,(trace_binary hT).trans ht,ha,hd,_,hs,_,ht',hs',ht'',hsx.mpr hz,mt htx.mp hbd⟩


private lemma towards_cut (hB : Binary C a B) {g k : Finset α}
    (hf : f ∈ B) (hk : k ∈ B) (he : e ∈ B)
    (hf' : f ⊂ k) (hg' : ¬ g ⊆ k)
    (tf : towards z e f) (tg : towards z e g) : towards z e k := by
  by_cases hz : z ∈ e
  · rw [towards,ite_eq_left hz] at tf tg ⊢
    rcases binary_nested hB _ hk _ he with h|h|h
    · exact h
    · exact False.elim (hg' (tg.trans h))
    obtain ⟨y,hy⟩ := binary_nonempty hB hf
    exact False.elim (disjoint_left.mp h (hf'.1 hy) (tf hy))
  rw [towards,ite_eq_right hz] at tf ⊢
  exact fun h => tf (Finset.ssubset_iff_subset_ne.mpr
    ⟨hf'.1.trans h.1,fun heq => hf'.2 (h.1.trans heq.symm.subset)⟩)

private lemma towards_middle (hB : Binary C a B) {g k : Finset α} {w : α}
    (hf : f ∈ B) (hg : g ∈ B) (hk : k ∈ B)
    (hf' : f ⊂ k) (hg' : ¬ g ⊆ k)
    (sep : ∀ e ∈ B, restrictSplit C S b e = d → (z ∈ e ↔ w ∉ e))
    (tf : ∃ e ∈ B, restrictSplit C S b e = d ∧ towards z e f)
    (tg : ∃ e ∈ B, restrictSplit C S b e = d ∧ towards z e g) :
    ∃ e ∈ B, restrictSplit C S b e = d ∧ towards z e k := by
  obtain ⟨u,hu,hue,huf⟩ := tf
  obtain ⟨v,hv,hve,hvg⟩ := tg
  have hu' := sep _ hu hue
  have hv' := sep _ hv hve
  have useU (h : towards z u g) := towards_cut hB hf hk hu hf' hg' huf h
  have useV (h : towards z v f) := towards_cut hB hf hk hv hf' hg' h hvg
  by_cases hzu : z ∈ u
  · rw [towards,ite_eq_left hzu] at huf
    by_cases hzv : z ∈ v
    · rw [towards,ite_eq_left hzv] at hvg
      rcases binary_nested hB _ hu _ hv with h|h|h
      · exact ⟨_,hv,hve,useV (by rw [towards,ite_eq_left hzv]; exact huf.trans h)⟩
      · exact ⟨_,hu,hue,useU (by rw [towards,ite_eq_left hzu]; exact hvg.trans h)⟩
      exact False.elim (disjoint_left.mp h hzu hzv)
    refine ⟨_,hv,hve,useV ?_⟩
    rw [towards,ite_eq_right hzv]
    intro h
    obtain ⟨y,hy⟩ := binary_nonempty hB hf
    rcases binary_nested hB _ hu _ hv with h'|h'|h'
    · exact hzv (h' hzu)
    · exact (hu'.mp hzu) (h' (by tauto : w ∈ v))
    · exact disjoint_left.mp h' (huf hy) (h.1 hy)
  rw [towards,ite_eq_right hzu] at huf
  by_cases hzv : z ∈ v
  · rw [towards,ite_eq_left hzv] at hvg
    refine ⟨_,hu,hue,useU ?_⟩
    rw [towards,ite_eq_right hzu]
    intro h
    obtain ⟨y,hy⟩ := binary_nonempty hB hg
    rcases binary_nested hB _ hu _ hv with h'|h'|h'
    · exact (hv'.mp hzv) (h' (by tauto : w ∈ u))
    · exact hzu (h' hzv)
    · exact disjoint_left.mp h' (h.1 hy) (hvg hy)
  rw [towards,ite_eq_right hzv] at hvg
  rcases binary_nested hB _ hu _ hv with h|h|h
  · refine ⟨_,hu,hue,useU ?_⟩
    rw [towards,ite_eq_right hzu]
    exact fun h' => hvg ⟨h'.1.trans h,fun hh => h'.2 (h.trans hh)⟩
  · refine ⟨_,hv,hve,useV ?_⟩
    rw [towards,ite_eq_right hzv]
    exact fun h' => huf ⟨h'.1.trans h,fun hh => h'.2 (h.trans hh)⟩
  · exact False.elim (disjoint_left.mp h (by tauto : w ∈ u) (by tauto : w ∈ v))

lemma preimage_connected (hB : Binary C a B) (hS : S ⊆ C) (hx : x ∉ C) (hb : b ∈ S)
    (hd : d.Nonempty) (hs : d ∈ B.image (restrictSplit C S b)) :
    EdgeConnected B (preimage C S a b x B d) := by
  classical
  obtain ⟨z,hz⟩ := hd
  obtain ⟨u,_,hu⟩ := mem_image.mp hs
  have hzS : z ∈ S := by
    rw [← hu] at hz
    exact (mem_inter.mp hz).2
  have hbd : b ∉ d := by
    rw [← hu,oriented_mem hb hS]
    tauto
  have sep (e : Finset α) (_ : e ∈ B) (he : restrictSplit C S b e = d) :
      z ∈ e ↔ b ∉ e := (oriented_mem hzS hS).mp (he.symm ▸ hz)
  intro k hk h
  rcases h with h|⟨f,hf,g,hg,hf',hg'⟩
  · exact h
  obtain ⟨hf,tf⟩ := mem_filter.mp hf
  obtain ⟨hg,tg⟩ := mem_filter.mp hg
  have hp {u : Finset α} (he : u ∈ B) := projection_criterion hB hS hx hb hz hzS hbd he
  rw [hp hf] at tf
  rw [hp hg] at tg
  exact mem_filter.mpr ⟨hk,(hp hk).mpr
    ⟨towards_middle hB hf hg hk hf' hg' sep tf.1 tg.1,
      towards_middle hB hf hg hk hf' hg' (w := z) (by
        intro e he he'
        have := sep e he he'
        tauto) tf.2 tg.2⟩⟩

end BackboneSplitsProof
