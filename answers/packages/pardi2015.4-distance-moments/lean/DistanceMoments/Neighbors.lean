module

public import DistanceMoments.Vertices

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H V' E' J : Type} {N : Cactus X V E H} {M : Cactus X V' E' J}
    {L : E → ℝ} {R : E' → ℝ} {p : H → ℝ} {q : J → ℝ}
    {x y z : V} {x' y' z' : V'} {h : H} {α β γ : X}
variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']


namespace Wiring
variable (w : Wiring N M L R p q)

lemma covers (h : H) (b : M.ordinary (w.idx h) y') :
    ∃ y, N.ordinary h y ∧ w.port h y y' := by
  obtain ⟨α,v⟩ := w.m.attachment b.1
  obtain ⟨y,t⟩ := w.n.pick_port h α
  have i : w.port h y y' := ⟨α,t,v⟩
  exact ⟨y,⟨t.1,(w.hub i).not.mpr b.2⟩,i⟩

lemma lift_parent (h : H) (u v : Bool)
    (b : (w.k h = 1 ∧ u = v) ∨ (w.k h = -1 ∧ u = !v)) :
    w.port h (N.parent h u) (M.parent (w.idx h) v) := by
  obtain ⟨z,a⟩ := w.cover (w.n.parent_at h u)
  have k := w.m.parent_ord (w.idx h) v
  obtain ⟨y,i,t⟩ := w.covers h k
  have c := w.ord a (w.n.parent_ord h _)
  have d : z = M.parent (w.idx h) v := by
    by_contra d
    apply w.m.distinct_value c k w.r d
    have s := w.n.extremes i w.l
    have m := w.m.extremes c w.r
    have j := w.offset t
    have l := w.offset a
    cases u <;> cases v <;> simp at b <;> rw [b] at j l <;> linarith
  exact d ▸ a

lemma chain_step (a : w.port h x x') (b : w.port h y y') (u : N.ordinary h x)
    (v : N.ordinary h y) (d : x ≠ y) (s : ∃ f ∈ N.spine h, N.joins f x y) :
    ∃ g ∈ M.spine (w.idx h), M.joins g x' y' := by
  refine (w.m.consecutive (w.ord a u) (w.ord b v) ((w.port_eq a b).not.mp d)).mpr ?_
  intro z' m j
  obtain ⟨z,k,t⟩ := w.covers h m
  have l := (w.m.chain_between (w.ord a u) (w.ord b v) m w.r).mp j
  rw [← w.span a b,← w.span a t,← w.span t b] at l
  have g := (w.n.chain_between u v k w.l).mpr l
  exact ((w.n.consecutive u v d).mp s z k g).imp (w.port_eq t a).mp (w.port_eq t b).mp

lemma move_entry (h : H) (u : Bool) : ∃ v, w.port h (N.parent h u) (M.parent (w.idx h) v) := by
  rcases w.sign h with ⟨a,_⟩|⟨a,_⟩
  · exact ⟨u,w.lift_parent h u u (Or.inl ⟨a,rfl⟩)⟩
  exact ⟨!u,w.lift_parent h u (!u) (Or.inr ⟨a,by simp⟩)⟩

end Wiring

variable [Fintype H] [Fintype J]
namespace TreeFit
variable (w : TreeFit N M L R p q)

lemma entry (h : H) (u : Bool) (g : N.joins (N.incoming h u) x y)
    (a : w.corr x x') (b : w.corr y y') :
    ∃ f, M.joins f x' y' := by
  obtain ⟨v,c⟩ := w.toWiring.move_entry h u
  have j := w.n.parent_join h u
  have m := w.toWiring.port_hub h
  have l : x = N.hybrid h ∨ x = N.parent h u := j.cases g.left
  have t : y = N.hybrid h ∨ y = N.parent h u := j.cases g.right
  have k := w.n.ne g
  refine ⟨M.incoming (w.idx h) v,?_⟩
  rcases l with rfl|rfl <;> rcases t with rfl|rfl
  · contradiction
  · rw [(w.toWiring.port_eq (a.2 h (w.n.hub h)) m).mp rfl,
      (w.toWiring.port_eq (b.2 h (w.n.parent_at h _)) c).mp rfl]
    exact w.m.parent_join _ _
  · rw [(w.toWiring.port_eq (b.2 h (w.n.hub h)) m).mp rfl,
      (w.toWiring.port_eq (a.2 h (w.n.parent_at h _)) c).mp rfl]
    exact (w.m.parent_join _ _).rev
  contradiction

lemma edge {e : E} (g : N.joins e x y) (a : w.corr x x') (b : w.corr y y') :
    ∃ f, M.joins f x' y' := by
  by_cases t : N.treeEdge e
  · obtain ⟨f,_,r⟩ := w.bridge a b g t
    exact ⟨f,r⟩
  unfold Cactus.treeEdge at t
  push Not at t
  obtain ⟨h,m⟩ := t
  have v := m
  rw [w.n.decompose,mem_insert,mem_insert] at v
  rcases v with rfl|rfl|v
  · exact w.entry h false g a b
  · exact w.entry h true g a b
  have i : N.cycleAt h x := ⟨e,m,g.left⟩
  have j : N.cycleAt h y := ⟨e,m,g.right⟩
  obtain ⟨f,_,d⟩ := w.toWiring.chain_step (a.2 h i) (b.2 h j)
    ⟨i,w.n.spine_ne v g.left⟩ ⟨j,w.n.spine_ne v g.right⟩ (w.n.ne g) ⟨e,v,g⟩
  exact ⟨f,d⟩

end TreeFit

end
end DistanceMoments
