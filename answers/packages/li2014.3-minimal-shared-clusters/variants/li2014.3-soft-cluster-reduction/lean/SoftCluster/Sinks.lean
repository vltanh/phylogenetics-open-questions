module

public import SoftCluster.Pairs
public import SoftCluster.Partitions

@[expose] public section

namespace SoftCluster

variable {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β]

theorem reach_live {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    {p r : α × α} (h : Reach F p r) (hr : Live f r) : Live f p := by
  intro he
  have hp : seed p ⊆ inverse f {f p.2} := by simp [he]
  have hs := (reach_iff F p r).mp h |>.trans ((closure_spec F _).2.2 _ (hf.2 _) hp)
  simp only [seed_subset, mem_inverse, Finset.mem_singleton] at hs
  exact hr (hs.1.trans hs.2.symm)

theorem live_size (F : Finset (Finset α)) {f : α → β} {p : α × α}
    (hp : Live f p) : 2 ≤ (projected F f p).card := by
  have h := Finset.card_le_card (Finset.image_mono f (closure_spec F (seed p)).1)
  unfold Live at hp
  simpa [projected, seed, hp] using h

theorem sink_minimal {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    {p : α × α} (hp : Sink F f p) : MinimalNontrivial (relabel f F) (projected F f p) := by
  refine ⟨image_stable hf (closure_spec F _).2.1, live_size F hp.1, ?_⟩
  intro B hb size sub
  obtain ⟨x,hx,y,hy,hne⟩ := exists_distinct_of_card size
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (sub hx)
  obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp (sub hy)
  have hr := hp.2 (a,b) ((reach_iff F p _).mpr (seed_subset.mpr ⟨ha,hb'⟩)) hne
  have hs : seed (a,b) ⊆ inverse f B :=
    seed_subset.mpr ⟨(mem_inverse _ _ _).mpr hx, (mem_inverse _ _ _).mpr hy⟩
  have incl := ((reach_closure F _ _).mp hr).trans
    ((closure_spec F _).2.2 _ (inverse_stable hf hb) hs)
  apply Finset.Subset.antisymm sub
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  exact (mem_inverse _ _ _).mp (incl hu)

theorem sink_inside {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    {B : Finset β} (hb : Stable (relabel f F) B) (size : 2 ≤ B.card) :
    ∃ p, Sink F f p ∧ projected F f p ⊆ B := by
  classical
  let Q := Finset.univ.filter (fun p : α × α => Live f p ∧ projected F f p ⊆ B)
  have hq : Q.Nonempty := by
    obtain ⟨x,hx,y,hy,hne⟩ := exists_distinct_of_card size
    obtain ⟨a,rfl⟩ := hf.1 x
    obtain ⟨b,rfl⟩ := hf.1 y
    refine ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ?_⟩⟩
    have hs : seed (a,b) ⊆ inverse f B :=
      seed_subset.mpr ⟨(mem_inverse _ _ _).mpr hx, (mem_inverse _ _ _).mpr hy⟩
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (mem_inverse _ _ _).mp ((closure_spec F _).2.2 _ (inverse_stable hf hb) hs hu)
  obtain ⟨p,hp,hmin⟩ := Q.exists_min_image (fun p => (close F (seed p)).card) hq
  obtain ⟨_, live, sub⟩ := Finset.mem_filter.mp hp
  refine ⟨p, ⟨live, ?_⟩, sub⟩
  intro r hr hl
  have hsub := (reach_closure F p r).mp hr
  have hrq : r ∈ Q := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hl, (Finset.image_mono f hsub).trans sub⟩
  exact (reach_closure F r p).mpr (Finset.eq_of_subset_of_card_le hsub (hmin r hrq)).symm.subset

theorem sinks_exact {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    (B : Finset β) :
    MinimalNontrivial (relabel f F) B ↔ ∃ p, Sink F f p ∧ projected F f p = B := by
  constructor
  · intro h
    obtain ⟨p,hp,sub⟩ := sink_inside hf h.1 h.2.1
    have hm := sink_minimal hf hp
    exact ⟨p, hp, h.2.2 _ hm.1 hm.2.1 sub⟩
  · rintro ⟨p,hp,rfl⟩
    exact sink_minimal hf hp

theorem sink_minimum {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    {p : α × α} (hp : Sink F f p)
    (hmin : ∀ r, Sink F f r → (projected F f p).card ≤ (projected F f r).card) :
    MinimumNontrivial (relabel f F) (projected F f p) := by
  have hm := sink_minimal hf hp
  refine ⟨hm.1, hm.2.1, ?_⟩
  intro B hb size
  obtain ⟨r,hr,hs⟩ := sink_inside hf hb size
  exact (hmin r hr).trans (Finset.card_le_card hs)

theorem sink_score [Fintype β] {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    (size : 2 ≤ Fintype.card β) (cost : Finset β → ℕ) (hc : Monotone cost) :
    ∃ p, Sink F f p ∧ ∀ B, Stable (relabel f F) B → 2 ≤ B.card →
      cost (projected F f p) ≤ cost B := by
  classical
  have hu : Stable (relabel f F) Finset.univ :=
    fun _ _ => Or.inr (Or.inl (Finset.subset_univ _))
  obtain ⟨p,hp,_⟩ := sink_inside hf hu (by simpa using size)
  let S := Finset.univ.filter (Sink F f)
  have hs : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨q,hq,hmin⟩ := S.exists_min_image (fun q => cost (projected F f q)) hs
  refine ⟨q,(Finset.mem_filter.mp hq).2,?_⟩
  intro B hb hsize
  obtain ⟨r,hr,sub⟩ := sink_inside hf hb hsize
  exact (hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)).trans (hc sub)

theorem sink_weight [Fintype β] {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    (size : 2 ≤ Fintype.card β) (w : β → ℕ) :
    ∃ p, Sink F f p ∧ ∀ B, Stable (relabel f F) B → 2 ≤ B.card →
      ∑ b ∈ projected F f p, w b ≤ ∑ b ∈ B, w b := by
  exact sink_score hf size (fun B => ∑ b ∈ B, w b)
    (fun _ _ sub => Finset.sum_le_sum_of_subset sub)

theorem sink_endpoints {F : Finset (Finset α)} {f : α → β} {p : α × α}
    (hp : Sink F f p) (x : β) :
    x ∈ projected F f p ↔ ∃ r : α × α, Reach F p r ∧ Reach F r p ∧ f r.1 = x := by
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := seed_subset.mp (closure_spec F (seed p)).1
    have hr : ∃ v ∈ close F (seed p), f u ≠ f v := by
      by_cases he : f u = f p.1
      · exact ⟨p.2, hb, by rw [he]; exact hp.1⟩
      · exact ⟨p.1, ha, he⟩
    obtain ⟨v,hv,ne⟩ := hr
    have h := (reach_iff F p (u,v)).mpr (seed_subset.mpr ⟨hu,hv⟩)
    exact ⟨(u,v), h, hp.2 _ h ne, rfl⟩
  · rintro ⟨r,h,_,rfl⟩
    exact Finset.mem_image_of_mem f (seed_subset.mp ((reach_iff F _ _).mp h)).1

omit [DecidableEq α] [Fintype α] in
theorem minimal_size_preserved {G : Finset (Finset β)} {A B : Finset β}
    (ha : Stable G A) (hs : 2 ≤ A.card) (hb : MinimalNontrivial G B)
    (hl : 2 ≤ (push A B).card) : (push A B).card = B.card := by
  by_cases h : 3 ≤ B.card
  · have hd : Disjoint B A := by
      rcases minimal_large_is_strong hb h ha with hba | hab | hd
      · have hn : B.Nonempty := Finset.card_pos.mp (by omega)
        rw [push_of_subset_block A B hba hn, Finset.card_singleton] at hl
        omega
      · have he := hb.2.2 A ha hs hab
        have hn : B.Nonempty := Finset.card_pos.mp (by omega)
        rw [push_of_subset_block A B he.symm.subset hn, Finset.card_singleton] at hl
        omega
      · exact hd
    apply Finset.card_image_iff.mpr
    intro x hx y _ he
    exact (collapse_equal he).resolve_left (fun hh => Finset.disjoint_left.mp hd hx hh.1)
  · have hle : (push A B).card ≤ B.card := Finset.card_image_le
    omega

theorem sink_persists {F : Finset (Finset α)} {f : α → β} (hf : Partition F f)
    {p : α × α} (hp : Sink F f p) {A : Finset β}
    (ha : Stable (relabel f F) A) (hs : 2 ≤ A.card)
    (hl : Live (collapse A ∘ f) p) :
    Sink F (collapse A ∘ f) p ∧
      (projected F (collapse A ∘ f) p).card = (projected F f p).card := by
  refine ⟨⟨hl, ?_⟩, ?_⟩
  · intro r hr hlr
    exact hp.2 r hr (fun he => hlr (congrArg (collapse A) he))
  · have he : projected F (collapse A ∘ f) p = push A (projected F f p) := by
      simp [projected, push, Finset.image_image]
    rw [he]
    apply minimal_size_preserved ha hs (sink_minimal hf hp)
    rw [← he]
    exact live_size F hl

end SoftCluster
