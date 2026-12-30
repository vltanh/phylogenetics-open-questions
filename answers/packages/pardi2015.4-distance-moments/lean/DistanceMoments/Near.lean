module

public import DistanceMoments.Transfer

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

def Cactus.near (N : Cactus X V E H) (x : V) (e : E) :=
  N.treeEdge e ∧ ∃ a, N.incident e a ∧ ∀ f, N.treeEdge f → (N.zone f x ↔ N.zone f a)

def Cactus.far (N : Cactus X V E H) (x : V) (e : E) (y : V) :=
  ¬ (N.zone e x ↔ N.zone e y)

lemma Cactus.valid.incident_zone (n : N.valid) (v : N.incident f a) (w : N.incident f b)
    (m : N.treeEdge e) (q : f ≠ e) : N.zone e a ↔ N.zone e b := by
  obtain ⟨c,i⟩ := v.join
  rcases i.cases w with t|t
  · rw [t]
  rw [t]
  exact i.same (n.zone m) q

lemma Cactus.valid.on_other_side (n : N.valid) (m : N.treeEdge e) (k : N.treeEdge f)
    (v : N.far x f y) (w : N.zone e x ↔ N.zone e y) (t : N.incident f a) :
    N.zone e x ↔ N.zone e a := by
  obtain ⟨g,b,c,r,d,i,o⟩ := (n.inside (n.zone m) w).witness (U := N.zone f) v
  have z := (i.through (n.zone k)).mp o
  subst g
  exact (r.same (n.zone m) fun _ q => q).trans (n.incident_zone i.left t m d)

lemma Cactus.valid.nested (n : N.valid) (r : N.near x e) (d : f ≠ e)
    (s : N.far x e y) (k : N.treeEdge f) (v : N.far x f y) (t : N.incident f a) :
    N.far x e a := by
  obtain ⟨m,b,u,w⟩ := r
  obtain ⟨c,j⟩ := u.join
  have p : ¬(N.zone e b ↔ N.zone e c) := (j.through (n.zone m)).mpr rfl
  have a₁ := w e m
  have a₂ : N.zone e c ↔ N.zone e y := by unfold far at s;tauto
  have a₃ := (w f k).trans (j.same (n.zone k) d.symm)
  have a₄ : N.far c f y := fun h => v (a₃.trans h)
  have z := n.on_other_side m k a₄ a₂ t
  exact fun h => s (h.trans (z.symm.trans a₂))

lemma Cactus.valid.inherit (n : N.valid) (r : N.near x e) (s : N.far x e y)
    (k : N.treeEdge f) (v : N.far x f y) (t : N.far x f z) :
    N.far x e z := by
  by_cases d : f = e
  · exact d ▸ t
  have u : N.incident f (N.ends f).1 := Or.inl rfl
  exact fun a => n.nested r d s k v u (n.on_other_side r.1 k t a u)

lemma Cactus.valid.exclusive (n : N.valid) (r : N.near x e) (t : N.near x f)
    (d : e ≠ f) (s : N.far x e y) : ¬N.far x f y := by
  obtain ⟨k,a,u,w⟩ := t
  exact fun v => n.nested r d.symm s k v u (w _ r.1)

lemma Cactus.valid.remote (n : N.valid) (r : N.near x e) :
    ∃ α, N.far x e (N.leaf α) := by
  obtain ⟨m,a,v,l⟩ := r
  obtain ⟨α,es,t,k⟩ := n.outside_leaf v m
  exact ⟨α,fun b => (t.single (e := e) (U := N.zone e)
    (fun f _ => n.zone m f)).mp k (b.symm.trans (l e m))⟩

lemma Cactus.valid.distinct_out (n : N.valid) (a : N.cycleAt h x) (b : N.cycleAt h y)
    (k : N.treeEdge e) (u : N.incident e x) (v : N.incident f y) (d : x ≠ y) : e ≠ f := by
  rintro rfl
  have s := n.same_region a b k (n.zone k)
  obtain ⟨z,g⟩ := u.join
  rcases g.cases v with t|t
  · exact d t.symm
  exact (g.through (n.zone k)).mpr rfl (t ▸ s)

lemma Cactus.valid.branches (n : N.valid) (a : ¬N.tip x) :
    ∃ e f g, N.near x e ∧ N.near x f ∧ N.near x g ∧ e ≠ f ∧ e ≠ g ∧ f ≠ g := by
  by_cases b : ∃ h, N.cycleAt h x
  · obtain ⟨h,m⟩ := b
    have j := n.hub h
    have r := n.parent_at h false
    have t := n.parent_at h true
    obtain ⟨e,v,w⟩ := n.exterior j
    obtain ⟨f,k,l⟩ := n.exterior r
    obtain ⟨g,u,o⟩ := n.exterior t
    exact ⟨e,f,g,⟨v,_,w,fun _ p => n.same_region m j p (n.zone p)⟩,
      ⟨k,_,l,fun _ p => n.same_region m r p (n.zone p)⟩,
      ⟨u,_,o,fun _ p => n.same_region m t p (n.zone p)⟩,
      n.distinct_out j r v w l (n.ne (n.parent_join h false)),
      n.distinct_out j t v w o (n.ne (n.parent_join h true)),
      n.distinct_out r t k l o (n.diff_parents h)⟩
  obtain ⟨e,f,g,u,v,w,k⟩ := card_eq_three.mp (n.card_vertex a)
  have t (i : E) (z : i ∈ ({e,f,g} : Finset E)) : N.near x i := by
    rw [← k] at z
    have q := atVertex_mem.mp z
    exact ⟨fun h p => b ⟨h,i,p,q⟩,x,q,fun _ _ => Iff.rfl⟩
  exact ⟨e,f,g,t e (by simp),t f (by simp),t g (by simp),u,v,w⟩

lemma Cactus.valid.free (n : N.valid) (a : ¬N.tip x) (y : V) :
    ∃ e f, N.near x e ∧ N.near x f ∧ e ≠ f ∧ ¬N.far x e y ∧ ¬N.far x f y := by
  obtain ⟨e,f,g,s,t,r,u,v,w⟩ := n.branches a
  by_cases b : N.far x e y
  · exact ⟨f,g,t,r,w,n.exclusive s t u b,n.exclusive s r v b⟩
  by_cases c : N.far x f y
  · exact ⟨e,g,s,r,v,b,n.exclusive t r w c⟩
  exact ⟨e,f,s,t,u,b,c⟩

end
end DistanceMoments
