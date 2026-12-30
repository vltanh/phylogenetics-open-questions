module

public import ThreeBlob.Fork

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

theorem no_reverse (h : N.Link u v) : ¬ N.Reach v u :=
  fun hc => (rises h).not_ge (rank_le hc)

theorem Bridge.closed {e : E} (hb : N.Bridge e) : N.Closed (N.head e) := by
  rintro _ _ ⟨f,rfl,rfl⟩ hf hn
  by_contra h
  exact hn (congrArg N.head (hb.2 _ hf h))

theorem bridge_in (h : N.Fork v i j) (hc : N.Closed v) {e : E} (he : N.head e = v) :
    N.Bridge e := by
  refine ⟨no_reverse (N.link_arc e),?_⟩
  intro f hf hn
  by_cases he' : N.head f = N.head e
  · exact h.unique_in he f he'
  rw [he] at hf hn he'
  exact (hn (hc (N.link_arc f) hf he')).elim

theorem enter_below [Fintype V] (h : N.Fork v i j) (hc : N.Closed v)
    {e f : E} (he : N.tail e = v) (hf : N.tail f = v) (hne : N.head e ≠ N.head f)
    (hi : N.Reach (N.head e) (N.tip i)) (hj : N.Reach (N.head f) (N.tip j))
    {x : V} (hx : N.Reach (N.head e) x) {g : E} (hg : N.head g = x) :
    g = e ∨ N.Reach (N.head e) (N.tail g) := by
  have he' : N.Link v (N.head e) := ⟨e,he,rfl⟩
  have hf' : N.Link v (N.head f) := ⟨f,hf,rfl⟩
  have hn : x ≠ v := fun h => no_reverse he' (h ▸ hx)
  have hv := hc (N.link_arc g) (hg.symm ▸ ReflTransGen.head he' hx) (hg.symm ▸ hn)
  have hs := (N.binary e f (he.trans hf.symm) (fun h => hne (congrArg N.head h))).1
  have hdis {u : V} (h₁ : N.Reach (N.head e) u) (h₂ : N.Reach (N.head f) u) : False := by
    obtain ⟨a,ha⟩ := N.reaches_tip u
    have hai := h.single (.single he') (fun h => no_reverse he' (h ▸ .refl))
      (h₁.trans ha) hi
    have haj := h.single (.single hf') (fun h => no_reverse hf' (h ▸ .refl))
      (h₂.trans ha) hj
    exact h.ne (hai.symm.trans haj)
  rcases hv.cases_head with h₀ | ⟨u,⟨q,hq,rfl⟩,hu⟩
  · rcases hs g (h₀.symm.trans he.symm) with rfl | rfl
    · exact .inl rfl
    have hhh := h.single (.single he') (fun h => no_reverse he' (h ▸ .refl))
      hi (hx.trans (hg ▸ hj))
    exact (h.ne hhh).elim
  rcases hs q (hq.trans he.symm) with rfl | rfl
  · exact .inr hu
  have h2 : N.Reach (N.head q) x := hg ▸ ReflTransGen.tail hu (N.link_arc g)
  exact (hdis hx h2).elim

theorem bridge_out [Fintype V] (h : N.Fork v i j) (hc : N.Closed v)
    {e f : E} (he : N.tail e = v) (hf : N.tail f = v) (hne : N.head e ≠ N.head f)
    (hi : N.Reach (N.head e) (N.tip i)) (hj : N.Reach (N.head f) (N.tip j)) :
    N.Bridge e := by
  refine ⟨no_reverse (N.link_arc e),?_⟩
  intro g hg hn
  exact (enter_below h hc he hf hne hi hj hg rfl).resolve_right hn

/-- `lem:fork` A closed fork is equivalent to a fork with all incident arcs bridges. -/
theorem star_iff [Fintype V] (N : Network V E) :
    N.Star ↔ ∃ v i j, N.Fork v i j ∧
      ∀ e, N.head e = v ∨ N.tail e = v → N.Bridge e := by
  constructor
  · rintro ⟨v,i,j,h,hc⟩
    refine ⟨v,i,j,h,?_⟩
    intro e he
    rcases he with he | he
    · exact bridge_in h hc he
    obtain ⟨a,b,ha,hb,hne,hi,hj⟩ := h.branches
    rcases (N.binary a b (ha.trans hb.symm) (fun h => hne (congrArg N.head h))).1 e
        (he.trans ha.symm) with rfl | rfl
    · exact bridge_out h hc ha hb hne hi hj
    exact bridge_out h.symm hc hb ha hne.symm hj hi
  rintro ⟨v,i,j,h,hb⟩
  obtain ⟨e,he,_⟩ := h.stable_arc
  exact ⟨v,i,j,h,he ▸ (hb e (.inl he)).closed⟩

end Network

end ThreeBlob
