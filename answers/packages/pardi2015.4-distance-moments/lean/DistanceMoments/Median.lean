module

public import DistanceMoments.Metric

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}
variable [Fintype E] [DecidableEq E] {L R : E → ℝ}
    {F G : Switch H → X × X → List E}

def Cactus.bt (N : Cactus X V E H) (x y z : V) :=
  ∀ e, N.treeEdge e → (N.zone e x ↔ N.zone e y) → (N.zone e x ↔ N.zone e z)

def Cactus.median (N : Cactus X V E H) (x a b c : V) :=
  N.bt a b x ∧ N.bt a c x ∧ N.bt b c x

omit [Fintype E] [DecidableEq E] in
lemma Cactus.bt.symm (k : N.bt x y z) : N.bt y x z :=
  fun e l v => v.trans (k e l v.symm)

omit [Fintype E] [DecidableEq E] in
lemma Cactus.bt.refine (k : N.bt x y z) (l : N.bt z y a) : N.bt x y a :=
  fun e m v => (k e m v).trans (l e m ((k e m v).symm.trans v))

lemma Cactus.valid.middle_path (n : N.valid) (p : N.simplePath x y (e :: es))
    (g : N.joins e x z) : N.bt x y z := by
  intro f t s
  exact p.monochrome (fun k _ => n.zone t k) s (by simp) g.right

lemma Cactus.valid.triple (n : N.valid) (p : N.simplePath x y es) (z : V) :
    ∃ a, N.median a x y z := by
  induction es generalizing x with
  | nil =>
    have b := p.nil
    subst y
    exact ⟨x,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  | cons e es ih =>
    obtain ⟨w,g,u⟩ := p.uncons
    by_cases t : N.bt x z w
    · obtain ⟨a,i,j,k⟩ := ih u
      exact ⟨a,(n.middle_path p g).refine i,t.refine j,k⟩
    unfold bt at t
    simp only [not_forall] at t
    obtain ⟨f,r,d,k⟩ := t
    have m : e = f := (g.through (n.zone r)).mp k
    subst f
    have l : N.near x e := ⟨r,x,g.left,fun _ _ => Iff.rfl⟩
    have j : N.far x e y := (p.single (U := N.zone e) (e := e) (fun _ _ => n.zone r _)).mp (by simp)
    refine ⟨x,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,?_⟩
    intro f b a
    by_contra h
    exact n.inherit l j b (fun s => h s.symm) (fun s => h (a.trans s.symm)) d

lemma Cactus.valid.med (n : N.valid) (x y z : V) : ∃ a, N.median a x y z :=
  n.triple (n.connected x y).choose_spec z

lemma Cactus.valid.branched (n : N.valid) (s : N.near x e) (r : N.far x e y)
    (t : ¬ N.far x e z) : N.bt y z x := by
  intro f b a
  by_contra k
  exact t (n.inherit s r b (fun q => k q.symm) (fun q => k (a.trans q.symm)))

lemma Cactus.valid.leaf_triple (n : N.valid) (x : V) :
    ∃ α β γ, N.median x (N.leaf α) (N.leaf β) (N.leaf γ) := by
  by_cases t : N.tip x
  · obtain ⟨α,rfl⟩ := t
    exact ⟨α,α,α,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  obtain ⟨e,f,g,i,j,k,a,b,c⟩ := n.branches t
  obtain ⟨α,p⟩ := n.remote i
  obtain ⟨β,q⟩ := n.remote j
  obtain ⟨γ,r⟩ := n.remote k
  exact ⟨α,β,γ,n.branched i p (n.exclusive j i a.symm q),
    n.branched i p (n.exclusive k i b.symm r),n.branched j q (n.exclusive k j c.symm r)⟩

lemma Cactus.valid.tree_fork (n : N.valid) (d : N.bt a b x) (y : V) :
    N.bt a y x ∨ N.bt b y x := by
  by_contra i
  obtain ⟨p,q⟩ := not_or.mp i
  unfold bt at p q
  simp only [not_forall] at p q
  obtain ⟨e,r,c,t⟩ := p
  obtain ⟨f,s,u,v⟩ := q
  have z : N.zone e b ↔ N.zone e x := by
    have k : ¬(N.zone e a ↔ N.zone e b) := fun i => t (d e r i)
    clear d
    tauto
  have w : N.zone f a ↔ N.zone f x := by
    have k : ¬(N.zone f b ↔ N.zone f a) := fun i => v (d.symm f s i)
    clear d
    tauto
  have a₀ := n.compatible (s := fun _ => false)
    (U := N.zone e) (W := N.zone f) (e := e) (f := f)
    (fun g _ => n.zone r g) (fun g _ => n.zone s g) c z
    (fun i => v (u.trans (i.symm.trans w))) v
  exact t (a₀.trans z)

lemma Cactus.valid.arm (n : N.valid) (x y : V) : ∃ α, N.bt y (N.leaf α) x := by
  by_cases b : N.tip x
  · obtain ⟨α,rfl⟩ := b
    exact ⟨α,fun _ _ t => t⟩
  obtain ⟨e,_,t,_,_,u,_⟩ := n.free b y
  obtain ⟨α,d⟩ := n.remote t
  exact ⟨α,(n.branched t d u).symm⟩

end
end DistanceMoments
