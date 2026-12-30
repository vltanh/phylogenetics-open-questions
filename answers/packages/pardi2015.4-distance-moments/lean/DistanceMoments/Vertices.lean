module

public import DistanceMoments.Coordinates

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H V' E' J : Type} {N : Cactus X V E H} {M : Cactus X V' E' J}
    {L : E → ℝ} {R : E' → ℝ} {p : H → ℝ} {q : J → ℝ}
    {x y z : V} {x' y' z' : V'} {h : H} {α β γ : X}
variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

variable [Fintype H] [Fintype J]

namespace TreeFit
variable (w : TreeFit N M L R p q)

lemma hub_coord (h : H) : N.coord M L R (N.hybrid h) (M.hybrid (w.idx h)) := by
  let t := w.toWiring
  obtain ⟨x,a⟩ := t.cover (w.n.parent_at h false)
  obtain ⟨y,b⟩ := t.cover (w.n.parent_at h true)
  have c := t.port_hub h
  have i := w.n.ne (w.n.parent_join h false)
  have j := w.n.ne (w.n.parent_join h true)
  have k := w.n.diff_parents h
  obtain ⟨α,a₁,a₂⟩ := c
  obtain ⟨β,b₁,b₂⟩ := a
  obtain ⟨γ,c₁,c₂⟩ := b
  have f : t.port h (N.hybrid h) (M.hybrid (w.idx h)) := t.port_hub h
  have g : t.port h (N.parent h false) x := ⟨β,b₁,b₂⟩
  have l : t.port h (N.parent h true) y := ⟨γ,c₁,c₂⟩
  exact w.median_coord (w.n.port_median a₁ b₁ c₁ i j k)
    (w.m.port_median a₂ b₂ c₂ ((t.port_eq f g).not.mp i)
      ((t.port_eq f l).not.mp j) ((t.port_eq g l).not.mp k))

lemma coord_cycle (u : N.coord M L R x x') (a : N.cycleAt h x) : M.cycleAt (w.idx h) x' :=
  w.m.node_cycle ((w.same (w.hub_coord h) u).mp (w.n.cycle_node (w.n.hub h) a)) (w.m.hub _)

lemma port_coord (a : w.toWiring.port h x x') : N.coord M L R x x' :=
  ((w.hub_coord h).left (w.n.cycle_node (w.n.hub h) (w.toWiring.port_left a))).right
    (w.m.cycle_node (w.m.hub _) (w.toWiring.port_right a))

def corr (x : V) (x' : V') :=
  N.coord M L R x x' ∧ ∀ h, N.cycleAt h x → w.toWiring.port h x x'

lemma corr_leaf (α : X) : w.corr (N.leaf α) (M.leaf α) :=
  ⟨w.leaf α,fun _ h => False.elim (w.n.internal h ⟨α,rfl⟩)⟩

lemma corr_rev (a : w.corr x x') : w.rev.corr x' x := by
  refine ⟨a.1.symm,fun j t => ?_⟩
  obtain ⟨i,rfl⟩ := w.idx.surjective j
  have k := w.rev.coord_cycle a.1.symm t
  change N.cycleAt (w.idx.symm (w.idx i)) x at k
  rw [Equiv.symm_apply_apply] at k
  exact w.toWiring.port_rev (a.2 i k)

lemma corr_all (x : V) : ∃ x', w.corr x x' := by
  by_cases t : ∃ h, N.cycleAt h x
  · obtain ⟨h,a⟩ := t
    obtain ⟨y,b⟩ := w.toWiring.cover a
    exact ⟨y,w.port_coord b,fun j k => w.n.only a k ▸ b⟩
  obtain ⟨y,b⟩ := w.complete x
  exact ⟨y,b,fun h k => False.elim (t ⟨h,k⟩)⟩

lemma corr_inj (a : w.corr x x') (b : w.corr y x') : x = y := by
  by_contra h
  obtain ⟨i,r,s⟩ := w.n.equal_node ((w.same a.1 b.1).mpr (.refl _ _)) h
  exact h ((w.toWiring.port_eq (a.2 i r) (b.2 i s)).mpr rfl)

lemma corr_unique (a : w.corr x x') (b : w.corr x y') : x' = y' :=
  w.rev.corr_inj (w.corr_rev a) (w.corr_rev b)

lemma bijection : ∃ f : V ≃ V', ∀ x, w.corr x (f x) := by
  choose f u using w.corr_all
  choose g v using w.rev.corr_all
  have l (x) : g (f x) = x := w.rev.corr_unique (v _) (w.corr_rev (u x))
  have r (x) : f (g x) = x := w.rev.corr_inj (w.corr_rev (u _)) (v x)
  exact ⟨⟨f,g,l,r⟩,u⟩

lemma bridge_end {e : E} {f : E'} (a : w.corr x x') (b : w.corr y y')
    (g : N.joins e x y) (t : N.treeEdge e) {u v : V'} (i : M.joins f u v) (r : M.treeEdge f)
    (c : M.sameNode x' u) (d : M.sameNode y' v) : x' = u := by
  by_contra k
  obtain ⟨j,z,l⟩ := w.m.equal_node c k
  obtain ⟨h,rfl⟩ := w.idx.surjective j
  have p := w.rev.coord_cycle a.1.symm z
  change N.cycleAt (w.idx.symm (w.idx h)) x at p
  rw [Equiv.symm_apply_apply] at p
  obtain ⟨α,A,B⟩ := a.2 h p
  have v₁ := (w.n.length_edge t g w.l _).mp ((w.n.port_side p t g.left).mp A)
  rw [a.1.right c α,b.1.right d α] at v₁
  have v₂ := (w.m.port_side l r i.left).mpr ((w.m.length_edge r i w.r _).mpr v₁)
  exact k (w.m.port_unique B v₂)

lemma bridge {e : E} (a : w.corr x x') (b : w.corr y y') (g : N.joins e x y) (t : N.treeEdge e) :
    ∃ f, M.treeEdge f ∧ M.joins f x' y' := by
  obtain ⟨f,u,v,r,i,c,d⟩ := w.adjacent a.1 b.1 ⟨e,x,y,t,g,.refl _ _,.refl _ _⟩
  rw [w.bridge_end a b g t i r c d,w.bridge_end b a g.rev t i.rev r d c]
  exact ⟨f,r,i⟩

end TreeFit

end
end DistanceMoments
