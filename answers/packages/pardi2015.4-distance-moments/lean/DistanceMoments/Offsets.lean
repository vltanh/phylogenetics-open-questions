module

public import DistanceMoments.Segments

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

lemma Cactus.valid.left_offset (n : N.valid) (h : H) (L : E → ℝ) :
    N.offset L h (N.parent h false) = N.shift L h + ∑ f ∈ N.spine h, L f := by
  have v := n.parent_join h false
  rw [n.delta_value (n.parent_at h false) (n.ne v).symm]
  refine congrArg (_ + ·) (sum_congr rfl fun f r => ?_)
  rw [gap_one ((v.through (n.side (in_spine.mp r).1 (spine_keep r true))).mpr (Or.inr rfl))]
  ring

lemma Cactus.valid.right_offset (n : N.valid) (h : H) (L : E → ℝ) :
    N.offset L h (N.parent h true) = N.shift L h - ∑ f ∈ N.spine h, L f := by
  have v := n.parent_join h true
  rw [n.delta_value (n.parent_at h true) (n.ne v).symm,sub_eq_add_neg,← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun f r => ?_)
  rw [gap_zero (v.same (n.side (in_spine.mp r).1 (spine_keep r true))
    (fun m => m.elim (in_spine.mp r).2.2.symm (n.kept h true)))]
  ring

lemma Cactus.valid.order (n : N.valid) (h : H) (l : ∀ e, 0 < L e) :
    N.offset L h (N.parent h true) < N.offset L h (N.parent h false) := by
  rw [n.left_offset,n.right_offset]
  have s := sum_pos (s := N.spine h) (f := L) (fun e _ => l e) (n.spine_pos h)
  linarith

lemma Cactus.valid.step_length (n : N.valid) (k : e ∈ N.spine h) (g : N.joins e x y)
    (l : ∀ e, 0 < L e) :
    |N.offset L h x - N.offset L h y| = 2 * L e := by
  have p := (in_spine.mp k).1
  have t := n.side p (spine_keep k true)
  rw [n.delta_value ⟨e,p,g.left⟩ (n.spine_ne k g.left),
    n.delta_value ⟨e,p,g.right⟩ (n.spine_ne k g.right),add_sub_add_left_eq_sub,
    ← sum_sub_distrib,sum_eq_single_of_mem e k]
  · have q := (g.through t).mpr (Or.inl rfl)
    have v := l e
    unfold gap
    split_ifs
    · exfalso;tauto
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
      ring
    exfalso;tauto
  intro f r v
  have c := g.same (n.side (in_spine.mp r).1 (spine_keep r true))
    (fun m => m.elim v.symm (spine_keep k true))
  rw [gap_congr (Iff.rfl (a := N.side h true f (N.hybrid h))) c,sub_self]

lemma Cactus.valid.witness_offset (n : N.valid) (h : H) (l : ∀ e, 0 < L e) (y : V) :
    ∃ x, N.cycleAt h x ∧ x ≠ N.hybrid h ∧ x ≠ y ∧ N.offset L h x ≠ 0 := by
  by_contra! v
  have p (u : Bool) := v _ (n.parent_at h u) (n.ne (n.parent_join h u)).symm
  have q (u : Bool) (r : N.parent h (!u) = y) : False := by
    obtain ⟨e,k,z,g,w⟩ := n.spare h u
    have a : N.parent h u ≠ y := by
      rw [← r];cases u
      · exact n.diff_parents h
      exact (n.diff_parents h).symm
    have b := v z ⟨e,(in_spine.mp k).1,g.right⟩ (n.spine_ne k g.right) (r ▸ w)
    have d := n.step_length k g l
    rw [b,p u a,sub_zero,abs_zero] at d
    linarith [l e]
  have t := n.order h l
  rw [p false (q true),p true (q false)] at t
  exact (lt_irrefl _ t)

lemma Cactus.valid.eval_local (n : N.valid) (a : N.attached h x α) (b : N.attached h y β)
    (u : Bool) (L : E → ℝ) :
    N.localLen L h u (N.leaf α) (N.leaf β) = N.localLen L h u x y := by
  refine sum_congr rfl (fun e m => congrArg (_ * ·) (gap_congr ?_ ?_))
  · exact a.2.rev.iff_of fun _ _ _ r g => not_not.mp fun q => r (n.boundary m (g.cross.mpr q))
  exact b.2.rev.iff_of fun _ _ _ r g => not_not.mp fun q => r (n.boundary m (g.cross.mpr q))

lemma Cactus.valid.eval_delta (n : N.valid) (a : N.attached h x α) (b : N.attached h y β)
    (L : E → ℝ) :
    N.delta L h (N.leaf α) (N.leaf β) = N.delta L h x y := by
  rw [delta,n.eval_local a b,n.eval_local a b,delta]

end
end DistanceMoments
