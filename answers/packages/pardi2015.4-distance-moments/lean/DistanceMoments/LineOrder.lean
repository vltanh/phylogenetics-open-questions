module

public import DistanceMoments.Chain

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

def Cactus.ordinary (N : Cactus X V E H) (h : H) (x : V) :=
  N.cycleAt h x ∧ x ≠ N.hybrid h

def Cactus.before (N : Cactus X V E H) (h : H) (x y : V) :=
  ∃ e ∈ N.spine h, ¬(N.side h true e (N.hybrid h) ↔ N.side h true e x) ∧
    (N.side h true e (N.hybrid h) ↔ N.side h true e y)

lemma Cactus.valid.chain_gap (n : N.valid) (a : N.ordinary h x) (b : N.ordinary h y) (d : x ≠ y) :
    N.before h x y ∨ N.before h y x := by
  obtain ⟨es,p,k⟩ := (n.on_chain a.1 b.1 a.2 b.2).simple
  cases es with
  | nil => exact False.elim (d p.nil)
  | cons e es =>
    have r := k e (by simp)
    have v : ∀ f ∈ e :: es, N.retained (fun _ => true) f := fun f i =>
      (n.local_keep (in_spine.mp (k _ i)).1).mpr (spine_keep (k _ i) true)
    have l := (p.single (U := N.side h true e) (e := e)
      (fun f i => n.kept_side r _ (v f i))).mp (by simp)
    by_cases c : N.side h true e (N.hybrid h) ↔ N.side h true e x
    · exact Or.inr ⟨e,r,fun t => l (c.symm.trans t),c⟩
    exact Or.inl ⟨e,r,c,by tauto⟩

lemma Cactus.valid.interval (n : N.valid) (a : N.ordinary h x) (b : N.ordinary h y)
    (t : N.before h x y) (L : E → ℝ) :
    N.offset L h x - N.offset L h y = 2 * N.localLen L h true x y := by
  obtain ⟨e,k,d,z⟩ := t
  rw [n.delta_value a.1 a.2,n.delta_value b.1 b.2,n.local_split a.1 b.1,
    gap_zero (U := (· = N.hybrid h)) (x := x) (y := y) (by simp [a.2,b.2]),
    mul_zero,zero_add,add_sub_add_left_eq_sub,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun f m => ?_
  rw [← n.cut_order k d z m]
  ring

lemma Cactus.valid.offset_lt (n : N.valid) (a : N.ordinary h x) (b : N.ordinary h y)
    (l : ∀ e, 0 < L e) (t : N.before h x y) :
    N.offset L h y < N.offset L h x := by
  rw [← sub_pos,n.interval a b t]
  obtain ⟨e,k,d,z⟩ := t
  refine mul_pos (by norm_num) (sum_pos' (fun f _ => mul_nonneg (l f).le ?_)
    ⟨e,(in_spine.mp k).1,mul_pos (l _) ?_⟩)
  · unfold gap;split <;> norm_num
  rw [gap_one (U := N.side h true e) (x := x) (y := y) (fun q => d (z.trans q.symm))]
  norm_num

lemma Cactus.valid.distinct_value (n : N.valid) (a : N.ordinary h x) (b : N.ordinary h y)
    (l : ∀ e, 0 < L e) (t : x ≠ y) : N.offset L h x ≠ N.offset L h y := by
  rcases n.chain_gap a b t with k|k
  · exact (n.offset_lt a b l k).ne'
  exact (n.offset_lt b a l k).ne

lemma Cactus.valid.chain_distance (n : N.valid) (a : N.ordinary h x) (b : N.ordinary h y)
    (l : ∀ e, 0 < L e) :
    |N.offset L h x - N.offset L h y| = 2 * N.localLen L h true x y := by
  by_cases d : x = y
  · subst y
    simp [localLen,gap]
  rcases n.chain_gap a b d with k|k
  · rw [abs_of_pos (sub_pos.mpr (n.offset_lt a b l k)),n.interval a b k]
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (n.offset_lt b a l k)),n.interval b a k]
  exact congrArg (_ * ·) (sum_congr rfl fun _ _ => congrArg (_ * ·) (gap_symm _ _ _))

lemma Cactus.valid.parent_ord (n : N.valid) (h : H) (u : Bool) : N.ordinary h (N.parent h u) :=
  ⟨n.parent_at h u,(n.ne (n.parent_join h u)).symm⟩

lemma Cactus.valid.extremes (n : N.valid) (a : N.ordinary h x) (l : ∀ e, 0 < L e) :
    N.offset L h (N.parent h true) ≤ N.offset L h x ∧
    N.offset L h x ≤ N.offset L h (N.parent h false) := by
  rw [n.left_offset,n.right_offset,n.delta_value a.1 a.2,sub_eq_add_neg,← sum_neg_distrib]
  constructor <;> apply add_le_add le_rfl <;> refine sum_le_sum fun f _ => ?_ <;>
    unfold gap <;> split <;> linarith [l f]

lemma Cactus.valid.balanced (n : N.valid) (a : N.ordinary h x) (L : E → ℝ) :
    N.localLen L h true (N.hybrid h) x + N.localLen L h false (N.hybrid h) x =
      ∑ e ∈ N.cycle h, L e := by
  have b := n.hub h
  have v : N.incoming h false ∉ insert (N.incoming h true) (N.spine h) := by
    simp [in_spine,n.distinct]
  have w : N.incoming h true ∉ N.spine h := by simp [in_spine]
  rw [n.local_split b a.1,n.local_split b a.1,gap_one (U := (· = N.hybrid h))
    (x := N.hybrid h) (y := x) (by simp [a.2]),mul_one,mul_one,n.decompose,sum_insert v,sum_insert w,
    add_add_add_comm,← sum_add_distrib,add_comm (L (N.incoming h true)),← add_assoc]
  refine congrArg (_ + ·) (sum_congr rfl fun e m => ?_)
  have k := (n.toggle m b a.1).not.mpr (by simp [a.2])
  unfold gap
  split_ifs <;> first | solve | ring | tauto

end
end DistanceMoments
