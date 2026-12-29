module

public import DistanceMoments.PortMedian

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

def Cactus.coord (N : Cactus X V E H) (M : Cactus X V' E' J)
    (L : E → ℝ) (R : E' → ℝ) (x : V) (y : V') :=
  ∀ α, N.dist L x (N.leaf α) = M.dist R y (M.leaf α)

lemma Cactus.coord.symm (v : N.coord M L R x x') :
    M.coord N R L x' x := fun α => (v α).symm

lemma Cactus.coord.left (v : N.coord M L R x x') (k : N.sameNode x y) : N.coord M L R y x' :=
  fun α => (k.equal_dist L _).symm.trans (v α)

lemma Cactus.coord.right (v : N.coord M L R x x') (k : M.sameNode x' y') : N.coord M L R x y' :=
  (v.symm.left k).symm

structure TreeFit (N : Cactus X V E H) (M : Cactus X V' E' J)
    (L : E → ℝ) (R : E' → ℝ) (p : H → ℝ) (q : J → ℝ) extends Wiring N M L R p q where
  leaf : ∀ α, N.coord M L R (N.leaf α) (M.leaf α)

namespace TreeFit
variable (w : TreeFit N M L R p q)

def rev : TreeFit M N R L q p := ⟨w.toWiring.rev,fun α => (w.leaf α).symm⟩

include w in
lemma lower (a : N.coord M L R x x') (b : N.coord M L R y y') :
    N.dist L x y ≤ M.dist R x' y' := by
  obtain ⟨α,h⟩ := w.n.arm y x
  have l := (N.distance_bt w.l _ _ _).mp h
  rw [a α,b α] at l
  linarith [M.dist_triangle w.r x' (M.leaf α) y']

include w in
lemma dist (a : N.coord M L R x x') (b : N.coord M L R y y') :
    N.dist L x y = M.dist R x' y' :=
  le_antisymm (w.lower a b) (w.rev.lower a.symm b.symm)

include w in
lemma same (a : N.coord M L R x x') (b : N.coord M L R y y') :
    N.sameNode x y ↔ M.sameNode x' y' := by
  rw [N.distance_node w.l,M.distance_node w.r,w.dist a b]

include w in
lemma interval (a : N.coord M L R x x') (b : N.coord M L R y y') (c : N.coord M L R z z') :
    N.bt x y z ↔ M.bt x' y' z' := by
  rw [N.distance_bt w.l,M.distance_bt w.r,w.dist a b,w.dist a c,w.dist c b]

include w in
lemma med_arm (a : N.median x (N.leaf α) (N.leaf β) (N.leaf γ))
    (b : M.median x' (M.leaf α) (M.leaf β) (M.leaf γ)) :
    N.dist L x (N.leaf α) = M.dist R x' (M.leaf α) := by
  have i := (N.distance_bt w.l _ _ _).mp a.1
  have j := (N.distance_bt w.l _ _ _).mp a.2.1
  have k := (N.distance_bt w.l _ _ _).mp a.2.2
  have l := (M.distance_bt w.r _ _ _).mp b.1
  have m := (M.distance_bt w.r _ _ _).mp b.2.1
  have n := (M.distance_bt w.r _ _ _).mp b.2.2
  rw [w.leaf α β,N.dist_symm L (N.leaf α) x] at i
  rw [w.leaf α γ,N.dist_symm L (N.leaf α) x] at j
  rw [w.leaf β γ,N.dist_symm L (N.leaf β) x] at k
  rw [M.dist_symm R (M.leaf α) x'] at l m
  rw [M.dist_symm R (M.leaf β) x'] at n
  linarith

include w in
lemma median_ge (a : N.median x (N.leaf α) (N.leaf β) (N.leaf γ))
    (b : M.median x' (M.leaf α) (M.leaf β) (M.leaf γ)) (δ : X) :
    N.dist L x (N.leaf δ) ≤ M.dist R x' (M.leaf δ) := by
  have k (z : X) (p : N.bt (N.leaf z) (N.leaf δ) x)
      (u : N.dist L x (N.leaf z) = M.dist R x' (M.leaf z)) :
      N.dist L x (N.leaf δ) ≤ M.dist R x' (M.leaf δ) := by
    have l := (N.distance_bt w.l _ _ _).mp p
    rw [w.leaf z δ,N.dist_symm L (N.leaf z) x,u,M.dist_symm R x' (M.leaf z)] at l
    linarith [M.dist_triangle w.r (M.leaf z) (M.leaf δ) x']
  rcases w.n.tree_fork a.1 (N.leaf δ) with p|p
  · exact k α p (w.med_arm a b)
  exact k β p (w.med_arm (β := α) (γ := γ) ⟨a.1.symm,a.2.2,a.2.1⟩ ⟨b.1.symm,b.2.2,b.2.1⟩)

include w in
lemma median_coord (a : N.median x (N.leaf α) (N.leaf β) (N.leaf γ))
    (b : M.median x' (M.leaf α) (M.leaf β) (M.leaf γ)) : N.coord M L R x x' :=
  fun δ => le_antisymm (w.median_ge a b δ) (w.rev.median_ge b a δ)

include w in
lemma complete (x : V) : ∃ x', N.coord M L R x x' := by
  obtain ⟨α,β,γ,a⟩ := w.n.leaf_triple x
  obtain ⟨y,b⟩ := w.m.med (M.leaf α) (M.leaf β) (M.leaf γ)
  exact ⟨y,w.median_coord a b⟩

include w in
lemma adjacent (a : N.coord M L R x x') (b : N.coord M L R y y')
    (l : N.adjNode x y) : M.adjNode x' y' := by
  obtain ⟨t,r⟩ := w.n.neighbor.mp l
  apply w.m.neighbor.mpr
  refine ⟨(w.same a b).not.mp t,fun z' v => ?_⟩
  obtain ⟨z,u⟩ := w.rev.complete z'
  exact (r z ((w.interval a b u.symm).mpr v)).imp
    (w.same a u.symm).mp (w.same b u.symm).mp

end TreeFit

end
end DistanceMoments
