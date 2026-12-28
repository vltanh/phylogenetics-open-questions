module

public import ThreeBlob.Paths

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

theorem third_port (h : i ≠ j) : ∃ k, k ≠ i ∧ k ≠ j := by
  exact (by decide : ∀ a b : Port, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b) i j h

theorem ports (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (d : Port) :
    d = i ∨ d = j ∨ d = k := by
  exact (by decide : ∀ a b c : Port, a ≠ b → c ≠ a → c ≠ b →
    ∀ x : Port, x = a ∨ x = b ∨ x = c) i j k hij hki hkj d

/-- `lem:fork` A deepest vertex reaching distinct taxa exists. -/
theorem fork_exists [Fintype V] (N : Network V E) : ∃ v i j, N.Fork v i j := by
  let F := univ.filter fun v => ∃ i j, i ≠ j ∧ N.Reach v (N.tip i) ∧ N.Reach v (N.tip j)
  have hm (x : V) {i j : Port} (hne : i ≠ j) (ha : N.Reach x (N.tip i))
      (hb : N.Reach x (N.tip j)) : x ∈ F :=
    mem_filter.mpr ⟨mem_univ _,i,j,hne,ha,hb⟩
  have root (i : Port) := forget (N.root_path (fun _ => false) (N.tip i))
  obtain ⟨v,hv,hmax⟩ := exists_max_image F N.rank
    ⟨N.root,hm _ (by decide : (0 : Port) ≠ 1) (root _) (root _)⟩
  obtain ⟨i,j,hij,hi,hj⟩ := (mem_filter.mp hv).2
  refine ⟨v,i,j,hij,hi,hj,?_⟩
  intro x a b hx hn ha hb
  by_contra hne
  exact (rank_lt hx hn.symm).not_ge (hmax _ (hm x hne ha hb))

namespace Fork

variable (h : N.Fork v i j)
include h

theorem symm : N.Fork v j i := ⟨h.ne.symm,h.right,h.left,h.single⟩

theorem internal (k : Port) : v ≠ N.tip k := by
  rintro rfl
  exact h.ne ((N.injective (end_tip h.left)).symm.trans (N.injective (end_tip h.right)))

theorem branches :
    ∃ e f : E, N.tail e = v ∧ N.tail f = v ∧ N.head e ≠ N.head f ∧
      N.Reach (N.head e) (N.tip i) ∧ N.Reach (N.head f) (N.tip j) := by
  rcases h.left.cases_head with he | ⟨x,⟨e,he,rfl⟩,hx⟩
  · exact (h.internal _ he).elim
  rcases h.right.cases_head with hf | ⟨y,⟨f,hf,rfl⟩,hy⟩
  · exact (h.internal _ hf).elim
  subst v
  refine ⟨e,f,rfl,hf,?_,hx,hy⟩
  intro heq
  exact h.ne (h.single (.single (N.link_arc e)) (fun h' => (N.step e).ne (congrArg N.rank h'.symm))
    hx (heq.symm ▸ hy))

theorem unique_in {e : E} (he : N.head e = v) : N.TreeArc e := by
  obtain ⟨a,b,ha,hb,hne,_,_⟩ := h.branches
  intro f hf
  exact (N.binary a b (ha.trans hb.symm) (fun he => hne (congrArg N.head he))).2
    f e (hf.trans (he.trans ha.symm)) (he.trans ha.symm)

theorem pair_only (hx : N.Reach v (N.tip k)) : k = i ∨ k = j := by
  obtain ⟨a,b,ha,hb,hne,hu,hv⟩ := h.branches
  rcases hx.cases_head with he | ⟨x,⟨e,he,rfl⟩,hy⟩
  · exact (h.internal _ he).elim
  have hr : N.Link v (N.head e) := ⟨e,he,rfl⟩
  have hlt := rises hr
  rcases (N.binary a b (ha.trans hb.symm) (fun h => hne (congrArg N.head h))).1
      e (he.trans ha.symm) with rfl | rfl
  · exact .inl (h.single (.single hr) (fun h => hlt.ne (congrArg N.rank h.symm)) hy hu)
  exact .inr (h.single (.single hr) (fun h => hlt.ne (congrArg N.rank h.symm)) hy hv)

theorem not_root : v ≠ N.root := by
  obtain ⟨k,hi,hj⟩ := third_port h.ne
  rintro rfl
  exact (h.pair_only (forget (N.root_path (fun _ => false) (N.tip k)))).elim hi hj

theorem stable_arc : ∃ e, N.head e = v ∧ N.TreeArc e :=
  ⟨_, N.enters _ h.not_root false, h.unique_in (N.enters _ h.not_root false)⟩

end Fork

/-- `lem:fork` Mandatory passage of all sampled descendants implies closure. -/
theorem closed_of_dominates [Fintype V] (hd : ∀ i, N.Reach v (N.tip i) →
    ∀ s, N.Under s v (N.tip i)) : N.Closed v := by
  intro u x hu hv hn
  by_contra hbad
  obtain ⟨e,rfl,rfl⟩ := hu
  obtain ⟨b,hb⟩ := N.onto e
  obtain ⟨s,hs,he⟩ := N.chosen_descendants (N.head e) (fun _ => b)
  have hp : N.parent s (N.head e) = N.tail e := by
    rw [parent,he _ (.inr rfl),hb]
  obtain ⟨i,hi⟩ := N.reaches_tip (N.head e)
  rcases comparable (hd i (hv.trans hi) s) (hs _ hi) with h₁ | h₂
  · rcases h₁.cases_tail with h | ⟨w,hw,hw'⟩
    · exact hn h
    rw [← hw'.2,hp] at hw
    exact hbad (forget hw)
  exact (rank_lt hv hn.symm).not_ge (rank_le (forget h₂))

theorem Closed.dominates (hc : N.Closed v) (h : N.Reach v x) (s : V → Bool) :
    N.Under s v x := by
  induction x using WellFounded.induction (measure N.rank).wf with
  | h x ih =>
    by_cases he : x = v
    · subst x
      exact .refl
    have hx : x ≠ N.root := by
      rcases h.cases_tail with hy | ⟨_,_,⟨e,_,rfl⟩⟩
      · exact (he hy).elim
      exact N.source e
    exact .tail (ih _ (rises (N.parent_link s hx)) (hc (N.parent_link s hx) h he)) ⟨hx,rfl⟩

end Network

end ThreeBlob
