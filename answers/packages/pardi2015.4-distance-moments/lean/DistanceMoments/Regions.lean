module

public import DistanceMoments.Median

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
variable [Fintype H]

def Cactus.sameNode (N : Cactus X V E H) (x y : V) :=
  ∀ f, N.treeEdge f → (N.zone f x ↔ N.zone f y)

def Cactus.adjNode (N : Cactus X V E H) (x y : V) :=
  ∃ e a b, N.treeEdge e ∧ N.joins e a b ∧ N.sameNode x a ∧ N.sameNode y b

omit [Fintype E] [DecidableEq E] [Fintype H] in
lemma Cactus.sameNode.symm (k : N.sameNode x y) : N.sameNode y x := fun f t => (k f t).symm

omit [Fintype E] [DecidableEq E] [Fintype H] in
lemma Cactus.sameNode.refl (N : Cactus X V E H) (x : V) : N.sameNode x x := fun _ _ => Iff.rfl

omit [Fintype E] [DecidableEq E] [Fintype H] in
lemma Cactus.sameNode.trans (k : N.sameNode x y) (l : N.sameNode y z) : N.sameNode x z :=
  fun f t => (k f t).trans (l f t)

omit [Fintype H] in
lemma Cactus.valid.cycle_node (n : N.valid) (a : N.cycleAt h x) (b : N.cycleAt h y) :
    N.sameNode x y := fun _ g => n.same_region a b g (n.zone g)

omit [Fintype H] in
lemma Cactus.valid.equal_node (n : N.valid) (k : N.sameNode x y) (d : x ≠ y) :
    ∃ h, N.cycleAt h x ∧ N.cycleAt h y := by
  obtain ⟨es,t⟩ := n.connected x y
  have s : ∀ e ∈ es, ∃ h, e ∈ N.cycle h := by
    intro e r
    by_contra a
    have b : N.treeEdge e := fun h z => a ⟨h,z⟩
    exact (t.single (U := N.zone e) (e := e) (fun f _ => n.zone b f)).mp r (k e b)
  cases es with
  | nil => exact False.elim (d t.nil)
  | cons e es =>
    obtain ⟨z,g,_⟩ := t.uncons
    obtain ⟨h,m⟩ := s e (by simp)
    have a : N.cycleAt h x := ⟨e,m,g.left⟩
    have r := t.reaches (P := fun f => ∃ j, f ∈ N.cycle j) s
    refine ⟨h,a,?_⟩
    exact (r.iff_of (U := N.cycleAt h) (by
      rintro f u v ⟨j,b⟩ p
      have b₁ : N.cycleAt j u := ⟨f,b,p.left⟩
      have b₂ : N.cycleAt j v := ⟨f,b,p.right⟩
      exact ⟨fun z => n.only b₁ z ▸ b₂,fun z => n.only b₂ z ▸ b₁⟩)).mp a

omit [Fintype H] in
lemma Cactus.valid.node_cycle (n : N.valid) (k : N.sameNode x y) (a : N.cycleAt h x) :
    N.cycleAt h y := by
  by_cases i : x = y
  · exact i ▸ a
  obtain ⟨j,b,c⟩ := n.equal_node k i
  exact n.only b a ▸ c

omit [Fintype H] in
lemma Cactus.valid.neighbor (n : N.valid) :
    N.adjNode x y ↔ ¬N.sameNode x y ∧
      ∀ z, N.bt x y z → N.sameNode x z ∨ N.sameNode y z := by
  constructor
  · rintro ⟨e,a,b,t,g,u,v⟩
    have h := (g.through (n.zone t)).mpr rfl
    have l : ¬ (N.zone e x ↔ N.zone e y) := fun q => h ((u e t).symm.trans (q.trans (v e t)))
    refine ⟨fun k => l (k _ t),fun z q => ?_⟩
    have w (f) (m : N.treeEdge f) (d : f ≠ e) : N.zone f x ↔ N.zone f y :=
      (u f m).trans ((g.same (n.zone m) d.symm).trans (v f m).symm)
    by_cases p : N.zone e x ↔ N.zone e z
    · left
      intro f m
      by_cases d : f = e
      · exact d.symm ▸ p
      exact q _ m (w f m d)
    right
    intro f m
    by_cases d : f = e
    · subst f
      clear q
      tauto
    exact (w f m d).symm.trans (q _ m (w f m d))
  rintro ⟨t,k⟩
  obtain ⟨es,p⟩ := n.connected x y
  induction es generalizing x with
  | nil => exact False.elim (t (p.nil ▸ sameNode.refl _ _))
  | cons e es ih =>
    obtain ⟨z,g,l⟩ := p.uncons
    by_cases b : N.treeEdge e
    · have v := k z (n.middle_path p g)
      exact ⟨e,x,z,b,g,sameNode.refl _ _,v.resolve_left (fun a => (g.through (n.zone b)).mpr rfl (a _ b))⟩
    have d : N.sameNode x z := fun f u => g.same (n.zone u) (fun s => b (s.symm ▸ u))
    have i : ¬N.sameNode z y := fun a => t (d.trans a)
    have r (a) (q : N.bt z y a) : N.sameNode z a ∨ N.sameNode y a :=
      (k a ((n.middle_path p g).refine q)).imp d.symm.trans id
    obtain ⟨f,u,v,t₁,g₁,j,k₁⟩ := ih i r l
    exact ⟨f,u,v,t₁,g₁,d.trans j,k₁⟩

omit [DecidableEq E] [Fintype E] [Fintype H] in
lemma Cactus.dist_symm_aux (N : Cactus X V E H) (L : E → ℝ) (x y : V) {B : Finset E} :
    (∑ e ∈ B, L e * gap (N.zone e) x y) = ∑ e ∈ B, L e * gap (N.zone e) y x :=
  sum_congr rfl fun _ _ => congrArg (_ * ·) (gap_symm _ _ _)

lemma Cactus.dist_symm (N : Cactus X V E H) (L : E → ℝ) (x y : V) :
    N.dist L x y = N.dist L y x := N.dist_symm_aux _ _ _

lemma Cactus.dist_triangle (N : Cactus X V E H) (l : ∀ e, 0 < L e) (x y z : V) :
    N.dist L x y ≤ N.dist L x z + N.dist L z y :=
  cost_triangle (N.adjusted_pos l) _ _ _ _ _

lemma Cactus.distance_bt (N : Cactus X V E H) (l : ∀ e, 0 < L e) (x y z : V) :
    N.bt x y z ↔ N.dist L x y = N.dist L x z + N.dist L z y := by
  rw [dist,dist,dist,bridgeLen,bridgeLen,bridgeLen]
  simpa only [bt,between,cutLength,bridge_mem] using
    between_length (N.adjusted_pos l) N.bridges N.zone x y z

lemma Cactus.distance_node (N : Cactus X V E H) (l : ∀ e, 0 < L e) (x y : V) :
    N.sameNode x y ↔ N.dist L x y = 0 := by
  have u : N.sameNode x y ↔ N.bt x x y :=
    ⟨fun a f t _ => a f t,fun a f t => a f t Iff.rfl⟩
  have k : N.dist L x x = 0 := by simp [dist,bridgeLen,gap]
  rw [u,N.distance_bt l,k,N.dist_symm L y x]
  constructor <;> intro z <;> linarith

lemma Cactus.sameNode.equal_dist (a : N.sameNode x y) (L : E → ℝ) (z : V) :
    N.dist L x z = N.dist L y z :=
  sum_congr rfl fun _ k => congrArg (_ * ·) (gap_congr (a _ (bridge_mem.mp k)) Iff.rfl)

end
end DistanceMoments
