module

public import DistanceMoments.Split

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

open scoped Classical

omit [Fintype H] [Fintype E] in
lemma list_cost (p : es.Nodup) (L : E → ℝ) :
    (es.map L).sum = ∑ e ∈ es.toFinset, L e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp p
    rw [List.map_cons,List.sum_cons,ih v,List.toFinset_cons,sum_insert (by simpa)]

lemma Cactus.valid.partition (n : N.valid) (w : E → ℝ) :
    (∑ e, w e) = (∑ e ∈ N.bridges, w e) + ∑ h, ∑ e ∈ N.cycle h, w e := by
  have d : (↑(univ : Finset H) : Set H).PairwiseDisjoint N.cycle := by
    intro i _ j _ l
    exact disjoint_left.mpr (fun _ a b => l (n.one a b))
  have g : Disjoint N.bridges (univ.biUnion N.cycle) := by
    refine disjoint_left.mpr (fun e m q => ?_)
    obtain ⟨h,_,p⟩ := mem_biUnion.mp q
    exact bridge_mem.mp m _ p
  have u : N.bridges ∪ univ.biUnion N.cycle = univ := by
    ext e
    simp [bridge_mem,Cactus.treeEdge]
    by_cases t : ∃ h, e ∈ N.cycle h
    · exact Or.inr t
    exact Or.inl (not_exists.mp t)
  rw [← sum_biUnion d,← sum_union g,u]

lemma Cactus.valid.expansion (n : N.valid) (p : N.simplePath x y es)
    (k : ∀ e ∈ es, N.retained s e) (L : E → ℝ) :
    (es.map L).sum = N.bridgeLen L x y + ∑ h, N.localLen L h (s h) x y := by
  have l : es.toFinset = univ.filter (fun f => f ∈ es) := by ext;simp
  rw [list_cost p.nodup,l,sum_filter,n.partition,bridgeLen]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun e m => ?_))
    (sum_congr rfl (fun h _ => sum_congr rfl (fun e m => ?_)))
  · rw [n.zone_path (bridge_mem.mp m) p];simp
  rw [n.side_path m p k];simp

lemma Cactus.valid.display (n : N.valid) (p : N.DisplayPaths F) (s : Switch H)
    (L : E → ℝ) (xy : X × X) :
    displayMetric L F s xy = N.bridgeLen L (N.leaf xy.1) (N.leaf xy.2) +
    ∑ h, N.localLen L h (s h) (N.leaf xy.1) (N.leaf xy.2) :=
  n.expansion (p _ _).1 (p _ _).2 L

variable [DecidableEq H]

lemma Cactus.valid.response (n : N.valid) (p : N.DisplayPaths F) (h : H)
    (L : E → ℝ) (xy : X × X) :
    response (displayMetric L F) h xy = N.delta L h (N.leaf xy.1) (N.leaf xy.2) := by
  rw [DistanceMoments.response,Pi.sub_apply,n.display p,n.display p,
    add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single_of_mem h (mem_univ _)]
  · simp [flip,delta]
  intro i _ b
  simp [flip,b]

lemma Cactus.valid.affine (n : N.valid) (p : N.DisplayPaths F) (L : E → ℝ) :
    Affine (displayMetric L F) (DistanceMoments.response (displayMetric L F)) := by
  intro s xy
  rw [n.display p,n.display p,add_assoc,← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl (fun h _ => by
    rw [n.response p,delta];cases s h <;> simp))

end
end DistanceMoments
