module

public import ThreeBlob.NetworkDefs

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

theorem link_arc (N : Network V E) (e : E) : N.Link (N.tail e) (N.head e) := ⟨e,rfl,rfl⟩

theorem rises (h : N.Link u v) : N.rank u < N.rank v := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact N.step e

theorem rank_le (h : N.Reach u v) : N.rank u ≤ N.rank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ ha ih => exact ih.trans (rises ha).le

theorem rank_lt (h : N.Reach u v) (hne : u ≠ v) : N.rank u < N.rank v := by
  rcases h.cases_head with h | ⟨x,hx,hy⟩
  · exact (hne h).elim
  exact (rises hx).trans_le (rank_le hy)

theorem parent_link (N : Network V E) (s : V → Bool) (hv : v ≠ N.root) :
    N.Link (N.parent s v) v :=
  ⟨_,rfl,N.enters v hv _⟩

theorem forget (h : N.Under s u v) : N.Reach u v :=
  ReflTransGen.mono (fun _ _ hv => hv.2 ▸ N.parent_link s hv.1) _ _ h

theorem root_path (N : Network V E) (s : V → Bool) (v : V) : N.Under s N.root v := by
  induction v using WellFounded.induction (measure N.rank).wf with
  | h v ih =>
    by_cases hv : v = N.root
    · subst v
      exact .refl
    exact .tail (ih _ (rises (N.parent_link s hv))) ⟨hv,rfl⟩

theorem reaches_tip [Fintype V] (N : Network V E) (v : V) : ∃ i, N.Reach v (N.tip i) := by
  let F := univ.filter (N.Reach v)
  have hm (u : V) (h : N.Reach v u) : u ∈ F := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨x,hx,hl⟩ := exists_max_image F N.rank ⟨v,hm _ .refl⟩
  have h := (mem_filter.mp hx).2
  rcases N.live x with ⟨i,rfl⟩ | ⟨e,rfl⟩
  · exact ⟨i,h⟩
  exact ((N.step e).not_ge (hl _ (hm _ (.tail h (N.link_arc e))))).elim

theorem end_tip (h : N.Reach (N.tip i) v) : N.tip i = v := by
  rcases h.cases_head with he | ⟨x,⟨e,he,_⟩,_⟩
  · exact he
  exact (N.final i e he).elim

theorem reaches_parent (hv : v ≠ u) (h : N.Reach u v) :
    ∃ b, N.Reach u (N.tail (N.pick v b)) := by
  rcases h.cases_tail with he | ⟨x,hx,⟨e,rfl,rfl⟩⟩
  · exact (hv he).elim
  obtain ⟨b,hb⟩ := N.onto e
  exact ⟨b,by rwa [hb]⟩

theorem chosen_descendants (N : Network V E) (u : V) (t : V → Bool) :
    ∃ s : V → Bool, (∀ v, N.Reach u v → N.Under s u v) ∧
      ∀ v, ¬ N.Reach u v ∨ v = u → s v = t v := by
  have hex (v : V) : ∃ b, (N.Reach u v → v ≠ u → N.Reach u (N.tail (N.pick v b))) ∧
      (¬ N.Reach u v ∨ v = u → b = t v) := by
    by_cases h : N.Reach u v ∧ v ≠ u
    · obtain ⟨b,hb⟩ := reaches_parent h.2 h.1
      exact ⟨b,fun _ _ => hb,fun h' => False.elim (by tauto)⟩
    exact ⟨t v,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim,fun _ => rfl⟩
  choose s hs hk using hex
  refine ⟨s,?_,hk⟩
  intro v
  induction v using WellFounded.induction (measure N.rank).wf with
  | h v ih =>
    intro hv
    by_cases he : v = u
    · subst v
      exact .refl
    have hr : v ≠ N.root := by
      rcases hv.cases_tail with h | ⟨_,_,⟨e,_,rfl⟩⟩
      · exact (he h).elim
      exact N.source e
    exact .tail (ih _ (rises (N.parent_link s hr)) (hs _ hv he)) ⟨hr,rfl⟩

theorem inherited_path (h : N.Under s u v)
    (he : ∀ w, N.Reach u w → N.Reach w v → w ≠ u → t w = s w) :
    N.Under t u v := by
  induction h with
  | refl => exact .refl
  | @tail x y hx hxy ih =>
    have hy := forget (N := N) (s := s) (ReflTransGen.single hxy)
    have hne : y ≠ u := by
      have h₁ := rank_le (forget hx)
      have h₂ := rises (N.parent_link s hxy.1)
      rw [hxy.2] at h₂
      rintro rfl
      exact h₂.not_ge h₁
    have hk := he y ((forget hx).trans hy) .refl hne
    exact .tail (ih fun w hw hw' hn => he w hw (hw'.trans hy) hn)
      ⟨hxy.1, by rw [parent,hk]; exact hxy.2⟩

theorem comparable (hu : N.Under s u x) (hv : N.Under s v x) :
    N.Under s u v ∨ N.Under s v u := by
  induction hu with
  | refl => exact .inr hv
  | @tail y z hy h ih =>
    rcases hv.cases_tail with he | ⟨w,hw,h'⟩
    · exact .inl (he ▸ (.tail hy h : N.Under s u z))
    rw [← h'.2,h.2] at hw
    exact ih hw

end Network

end ThreeBlob
