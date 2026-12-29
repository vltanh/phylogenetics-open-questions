module

public import DistanceMoments.Regions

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

omit [Fintype H] in
lemma Cactus.valid.only_exit (n : N.valid) (a : N.cycleAt h x)
    (t : N.treeEdge e) (d : N.incident e x) (u : N.treeEdge f) (w : N.incident f x) : e = f := by
  have b : (N.atVertex x \ N.atCycle h x).card = 1 := by
    rw [card_sdiff_of_subset (cycle_subset N h x),n.card_vertex (n.internal a),n.card_cycle a]
  obtain ⟨z,k⟩ := card_eq_one.mp b
  have l (i) (v : N.treeEdge i) (j : N.incident i x) : i = z :=
    mem_singleton.mp (show i ∈ ({z} : Finset E) from k ▸ mem_sdiff.mpr
      ⟨atVertex_mem.mpr j,fun c => v h (atCycle_mem.mp c).1⟩)
  exact (l e t d).trans (l f u w).symm

omit [Fintype H] in
lemma Cactus.valid.port_side (n : N.valid) (a : N.cycleAt h x)
    (t : N.treeEdge e) (d : N.incident e x) :
    N.attached h x α ↔ N.far x e (N.leaf α) := by
  constructor
  · intro k
    obtain ⟨es,l,u⟩ := k.2.simple
    cases es with
    | nil => exact False.elim (n.internal a ⟨α,l.nil.symm⟩)
    | cons f es =>
      obtain ⟨_,i,_⟩ := l.uncons
      have j := n.only_exit a t d (n.cycle_exterior a i.left (u _ (by simp))) i.left
      exact (l.single (U := N.zone e) (e := e) (fun _ _ => n.zone t _)).mp (by simp [j])
  intro k
  obtain ⟨y,i⟩ := d.join
  have z := n.zone t
  have b := (i.through z).mpr rfl
  have r := n.inside z (show N.zone e y ↔ N.zone e (N.leaf α) by unfold far at k;tauto)
  refine ⟨a,(i.step (P := fun f => f ∉ N.cycle h) (t h)).comp ?_⟩
  refine r.stay (U := fun v => ¬(N.zone e x ↔ N.zone e v)) ?_ b ?_
  · intro f x y p g
    exact iff_congr Iff.rfl (g.same z p) |>.not
  exact fun f z _ i j u => j (n.cycle_node a ⟨f,u,i⟩ e t)

omit [Fintype H] in
lemma Cactus.valid.port_between (n : N.valid) (a : N.attached h x α)
    (b : N.attached h y β) (d : x ≠ y) (c : N.cycleAt h z) :
    N.bt (N.leaf α) (N.leaf β) z := by
  obtain ⟨e,t,g⟩ := n.exterior a.1
  obtain ⟨f,u,i⟩ := n.exterior b.1
  have l (k) (r : N.treeEdge k) (w : N.incident k x) : N.near z k :=
    ⟨r,x,w,n.cycle_node c a.1⟩
  have p : N.near z f := ⟨u,y,i,n.cycle_node c b.1⟩
  have j : N.far z e (N.leaf α) := fun q =>
    (n.port_side a.1 t g).mp a (((n.cycle_node a.1 c) _ t).trans q)
  have k : N.far z f (N.leaf β) := fun q =>
    (n.port_side b.1 u i).mp b (((n.cycle_node b.1 c) _ u).trans q)
  exact n.branched (l _ t g) j (n.exclusive p (l _ t g) (n.distinct_out a.1 b.1 t g i d).symm k)

omit [Fintype H] in
lemma Cactus.valid.port_median (n : N.valid) (a : N.attached h x α)
    (b : N.attached h y β) (c : N.attached h z γ) (d : x ≠ y) (u : x ≠ z) (v : y ≠ z) :
    N.median x (N.leaf α) (N.leaf β) (N.leaf γ) :=
  ⟨n.port_between a b d a.1,n.port_between a c u a.1,n.port_between b c v a.1⟩

lemma Cactus.valid.length_edge (n : N.valid) (t : N.treeEdge e) (g : N.joins e x y)
    (l : ∀ e, 0 < L e) (z : V) :
    N.far x e z ↔ N.dist L y z < N.dist L x z := by
  have a : 0 < N.dist L x y := by
    refine sum_pos' (fun f _ => mul_nonneg (N.adjusted_pos l _).le ?_)
      ⟨e,bridge_mem.mpr t,?_⟩
    · unfold gap;split <;> norm_num
    rw [gap_one ((g.through (n.zone t)).mpr rfl),mul_one]
    exact N.adjusted_pos l e
  have i (f) (b : N.treeEdge f) (d : f ≠ e) := g.same (n.zone b) d.symm
  constructor
  · intro k
    have r : N.bt x z y := by
      intro f b q
      exact i f b (fun s => k (s ▸ q))
    rw [(N.distance_bt l _ _ _).mp r]
    exact lt_add_of_pos_left _ a
  intro j p
  have r : N.bt y z x := by
    intro f b q
    by_cases w : f = e
    · subst f;exact q.trans p.symm
    exact (i f b w).symm
  rw [(N.distance_bt l _ _ _).mp r,N.dist_symm L y x] at j
  linarith

end
end DistanceMoments
