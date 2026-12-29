module

public import DistanceMoments.Align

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

variable {p q : H → ℝ}

omit [Fintype H] in
lemma Cactus.valid.incident_iff (n : N.valid) (r : N.retained s e) :
    N.incident e (N.hybrid h) ↔ e = N.bridge h ∨ e = N.incoming h (s h) := by
  rw [← atVertex_mem,n.hubSet,n.entrySet,mem_insert,mem_insert,mem_singleton]
  have t := r h
  cases v : s h <;> simp [v] at t ⊢ <;> simp [t]

omit [Fintype H] in
lemma Cactus.valid.bridge_entry (n : N.valid) (u : N.DisplayPaths F)
    (s : Switch H) (xy : X × X) (h : H) :
    N.bridge h ∈ F s xy ↔ N.incoming h (s h) ∈ F s xy := by
  let U := N.zone (N.bridge h)
  let W := fun z => (U z ↔ z = N.hybrid h)
  have k := n.zone (n.out h).2
  have b : ∀ e ∈ F s xy, N.crosses W e ↔ e = N.incoming h (s h) := by
    intro e a
    have i : N.joins e (N.ends e).1 (N.ends e).2 := Or.inl rfl
    have z : ¬ (U (N.ends e).1 ↔ U (N.ends e).2) ↔ e = N.bridge h := k _
    have y := (n.hub_cross (z := N.hybrid h) i).trans (n.incident_iff ((u s xy).2 _ a))
    have f : N.bridge h ≠ N.incoming h (s h) :=
      fun g => (n.out h).2 h (g.symm ▸ (n.entrance h (s h)).1)
    unfold crosses W
    grind
  rw [(u s xy).1.single (e := N.bridge h) (U := U) (fun e _ => k e),(u s xy).1.single b]
  have l (a : X) : N.leaf a ≠ N.hybrid h := fun t => n.internal (n.hub h) ⟨a,t⟩
  simp [W,l]
  tauto

omit [Fintype H] [Fintype E] in
lemma Cactus.DisplayPaths.inc_sum (u : N.DisplayPaths F)
    (s : Switch H) (xy : X × X) (h : H) (c : ℝ) :
    (∑ e ∈ (F s xy).toFinset,
      if N.incoming h false = e ∨ N.incoming h true = e then c else 0) =
    if N.incoming h (s h) ∈ F s xy then c else 0 := by
  have w : (∑ e ∈ (F s xy).toFinset,
      if N.incoming h false = e ∨ N.incoming h true = e then c else 0) =
    ∑ e ∈ (F s xy).toFinset, if N.incoming h (s h) = e then c else 0 := by
    refine sum_congr rfl fun e a => ?_
    have b := ((u s xy).2 _ (List.mem_toFinset.mp a) h).symm
    cases v : s h <;> simp [v] at b ⊢ <;> simp [b]
  rw [w]
  simp

lemma Cactus.valid.no_cost (n : N.valid) (u : N.DisplayPaths F)
    (s : Switch H) (xy : X × X) (t : H → ℝ) :
    displayMetric (N.Transfer t) F s xy = 0 := by
  rw [displayMetric,list_cost (u s xy).1.nodup]
  unfold Transfer
  rw [sum_comm]
  refine sum_eq_zero fun h _ => ?_
  rw [sum_sub_distrib,u.inc_sum]
  simp [n.bridge_entry u]

omit [Fintype E] [DecidableEq E] [Fintype H] in
lemma metric_add (L R : E → ℝ) (F : Switch H → X × X → List E) (s : Switch H) (xy : X × X) :
    displayMetric (L + R) F s xy = displayMetric L F s xy + displayMetric R F s xy := by
  unfold displayMetric
  induction F s xy with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]
    ring

lemma Cactus.valid.subtract (n : N.valid) (u : N.DisplayPaths F)
    (v : ∀ h, N.Signed M L R p q h)
    (r : N.SameSkeleton M) (m : M.valid) (l : ∀ e, 0 < L e) (o : ∀ e, 0 < R e) :
    ∃ t : H → ℝ, ∃ D : E → ℝ, R = L + N.Transfer t + D ∧
      (∀ h, ∀ e ∈ N.cycle h, D e = 0) ∧
      ∀ s xy, displayMetric R F s xy = displayMetric L F s xy +
        N.bridgeLen D (N.leaf xy.1) (N.leaf xy.2) := by
  let t := fun h => L (N.incoming h false) - R (N.incoming h false)
  let D := R - (L + N.Transfer t)
  have a : R = L + N.Transfer t + D := (add_sub_cancel _ _).symm
  have k (h : H) (e : E) (b : e ∈ N.cycle h) : D e = 0 := by
    have z (j : H) : N.bridge j ≠ e := fun g => (n.out j).2 h (g.symm ▸ b)
    have y : N.Transfer t e =
        -(if N.incoming h false = e ∨ N.incoming h true = e then t h else 0) := by
      rw [Transfer,sum_eq_single_of_mem h (mem_univ _)]
      · rw [ite_eq_right (z h),zero_sub]
      intro j _ d
      have f (u : Bool) : N.incoming j u ≠ e := fun g =>
        d (n.one (n.entrance j u).1 (g.symm ▸ b))
      simp [z,f]
    change R e - (L e + N.Transfer t e) = 0
    rw [y]
    split
    next d =>
      rcases d with g|g <;> rw [← g] <;> unfold t
      · ring
      linarith [((v h).orient r n m l o).2]
    next d =>
      rw [(v h).chain r n m l o (in_spine.mpr ⟨b,Ne.symm (not_or.mp d).1,Ne.symm (not_or.mp d).2⟩)]
      ring
  refine ⟨t,D,a,k,fun s xy => ?_⟩
  have b (h : H) (x y : V) (u : Bool) : N.localLen D h u x y = 0 :=
    sum_eq_zero fun e m => by rw [k h e m,zero_mul]
  rw [a,metric_add,metric_add,n.no_cost u,add_zero,n.display u s D]
  simp [b]

omit [Fintype E] [DecidableEq E] [Fintype H] in
lemma Cactus.SameSkeleton.crosses (r : N.SameSkeleton M) (U : V → Prop) (e : E) :
    N.crosses U e ↔ M.crosses U e := by
  have g : N.joins e (N.ends e).1 (N.ends e).2 := Or.inl rfl
  exact g.cross.trans (((r.1 _ _ _).mp g).cross.symm)

omit [Fintype E] [DecidableEq E] in
lemma Cactus.SameHybridParameters.recode (v : N.SameHybridParameters M p q) :
    ∃ k : Switch H ≃ Switch H,
      (∀ s e, N.retained s e ↔ M.retained (k s) e) ∧
      ∀ s, weight p s = weight q (k s) := by
  classical
  let f (h : H) (b : Bool) := if N.incoming h = M.incoming h ∧ p h = q h then b else !b
  have w (h : H) (b : Bool) : f h (f h b) = b := by unfold f;split <;> simp
  let k : Switch H ≃ Switch H :=
    ⟨fun s h => f h (s h),fun s h => f h (s h),fun s => funext (fun h => w _ _),
      fun s => funext (fun h => w _ _)⟩
  refine ⟨k,fun s e => forall_congr' (fun h => ?_),fun s => prod_congr rfl fun h _ => ?_⟩
  · change e ≠ N.incoming h (!(s h)) ↔ e ≠ M.incoming h (!(f h (s h)))
    unfold f
    split
    next a => rw [a.1]
    next a => rw [((v.2.2 h).resolve_left a).1]
  change (if s h then p h else 1 - p h) = if f h (s h) then q h else 1 - q h
  by_cases a : N.incoming h = M.incoming h ∧ p h = q h
  · unfold f
    rw [ite_eq_left a,a.2]
  unfold f
  rw [ite_eq_right a]
  cases s h <;> simp [((v.2.2 h).resolve_left a).2]

omit [Fintype H] in
lemma Cactus.SameSkeleton.equal_paths (r : N.SameSkeleton M) (n : N.valid)
    (u : N.DisplayPaths F) (v : M.DisplayPaths G) {t : Switch H}
    (w : ∀ e, N.retained s e ↔ M.retained t e) (L : E → ℝ) (xy : X × X) :
    displayMetric L F s xy = displayMetric L G t xy := by
  rw [displayMetric,displayMetric,list_cost (u s xy).1.nodup,list_cost (v t xy).1.nodup]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [List.mem_toFinset]
  by_cases b : N.retained s e
  · obtain ⟨U,c⟩ := n.retained_cut b
    have z (f) (a : f ∈ G t xy) := (r.crosses U f).symm.trans (c f ((w f).mpr ((v t xy).2 f a)))
    rw [(u s xy).1.single (e := e) (U := U) (fun f a => c f ((u s xy).2 _ a)),
      (v t xy).1.single z,r.2.1]
  exact iff_of_false (fun a => b ((u s xy).2 _ a)) (fun a => b ((w e).mpr ((v t xy).2 _ a)))

end
end DistanceMoments
