module

public import DistanceMoments.LineOrder

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}


def between (edges : Finset E) (side : E → V → Prop) (x y z : V) :=
  ∀ e ∈ edges, (side e x ↔ side e y) → (side e x ↔ side e z)

def cutLength (edges : Finset E) (side : E → V → Prop) (L : E → ℝ) (x y : V) :=
  ∑ e ∈ edges, L e * gap (side e) x y

lemma gap_triangle (U : V → Prop) (x y z : V) : gap U x y ≤ gap U x z + gap U z y := by
  unfold gap
  split_ifs <;> first | solve | norm_num | tauto

lemma cost_triangle {L : E → ℝ} (l : ∀ e, 0 < L e) (edges : Finset E) (side : E → V → Prop)
    (x y z : V) : cutLength edges side L x y ≤
      cutLength edges side L x z + cutLength edges side L z y := by
  rw [cutLength,cutLength,cutLength,← sum_add_distrib]
  exact sum_le_sum fun e _ => by rw [← mul_add];exact mul_le_mul_of_nonneg_left (gap_triangle _ _ _ _) (l _).le

lemma between_length {L : E → ℝ} (l : ∀ e, 0 < L e) (edges : Finset E) (side : E → V → Prop)
    (x y z : V) :
    between edges side x y z ↔ cutLength edges side L x y =
      cutLength edges side L x z + cutLength edges side L z y := by
  have k (e : E) (_ : e ∈ edges) : 0 ≤ L e *
      (gap (side e) x z + gap (side e) z y - gap (side e) x y) :=
    mul_nonneg (l e).le (sub_nonneg.mpr (gap_triangle _ _ _ _))
  have d : between edges side x y z ↔
      ∀ e ∈ edges, L e * (gap (side e) x z + gap (side e) z y - gap (side e) x y) = 0 := by
    refine forall_congr' fun e => forall_congr' fun _ => ?_
    rw [mul_eq_zero,or_iff_right (l e).ne']
    unfold gap
    split_ifs <;> norm_num <;> tauto
  rw [d,← sum_eq_zero_iff_of_nonneg k]
  simp only [cutLength,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,sub_eq_zero]
  exact eq_comm

variable [Fintype E] [DecidableEq E] {L : E → ℝ}

lemma Cactus.valid.chain_between (n : N.valid) (a : N.ordinary h x) (b : N.ordinary h y)
    (c : N.ordinary h z) (l : ∀ e, 0 < L e) :
    between (N.cycle h) (N.side h true) x y z ↔
      |N.offset L h x - N.offset L h y| =
        |N.offset L h x - N.offset L h z| + |N.offset L h z - N.offset L h y| := by
  rw [n.chain_distance a b l,n.chain_distance a c l,n.chain_distance c b l,← mul_add,
    mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]
  exact between_length l _ _ _ _ _

lemma Cactus.valid.direct_chain (n : N.valid) (a : N.ordinary h x) (b : N.ordinary h y)
    (g : N.joins e x y) (m : e ∈ N.spine h)
    (c : N.ordinary h z) (t : between (N.cycle h) (N.side h true) x y z) :
    z = x ∨ z = y := by
  by_contra k
  obtain ⟨p,q⟩ := not_or.mp k
  have w (u : V) (d : N.ordinary h u) (r : z ≠ u) :
      ∃ f ∈ N.spine h, ¬(N.side h true f u ↔ N.side h true f z) := by
    rcases n.chain_gap d c (Ne.symm r) with ⟨f,v,j,i⟩|⟨f,v,j,i⟩
    · exact ⟨f,v,fun l => j (i.trans l.symm)⟩
    exact ⟨f,v,fun l => j (i.trans l)⟩
  obtain ⟨f,s,r⟩ := w x a p
  obtain ⟨k,l,i⟩ := w y b q
  have u := (n.local_keep (in_spine.mp m).1 (s := fun _ => true)).mpr (spine_keep m true)
  have v : e = f := by_contra fun d =>
    r (t _ (in_spine.mp s).1 (not_not.mp fun b => d ((n.kept_side s e u).mp (g.cross.mpr b))))
  have j : e = k := by
    by_contra d
    have t₁ := not_not.mp fun b => d ((n.kept_side l e u).mp (g.cross.mpr b))
    exact i (t₁.symm.trans (t _ (in_spine.mp l).1 t₁))
  subst f k
  have d₀ := g.cross.mp ((n.kept_side m e u).mpr rfl)
  clear t w
  grind

lemma Cactus.valid.consecutive (n : N.valid) (a : N.ordinary h x) (b : N.ordinary h y)
    (d : x ≠ y) :
    (∃ f ∈ N.spine h, N.joins f x y) ↔
      ∀ z, N.ordinary h z → between (N.cycle h) (N.side h true) x y z → z = x ∨ z = y := by
  refine ⟨?_,fun v => ?_⟩
  · rintro ⟨e,k,g⟩ z
    exact n.direct_chain a b g k
  obtain ⟨es,p,q⟩ := (n.on_chain a.1 b.1 a.2 b.2).simple
  cases es with
  | nil => exact False.elim (d p.nil)
  | cons e es =>
    obtain ⟨z,g,_⟩ := p.uncons
    have k := q e (by simp)
    have t := v z ⟨⟨e,(in_spine.mp k).1,g.right⟩,n.spine_ne k g.right⟩ (by
      intro f m w
      by_cases i : f = N.deleted h true
      · simp [Cactus.side,i]
      have u (l) (r : l ∈ e :: es) :=
        (n.side m i l).trans (or_iff_left (spine_keep (q l r) true))
      exact p.monochrome u w (by simp) g.right)
    exact ⟨e,k,(t.resolve_left (n.ne g).symm) ▸ g⟩

end
end DistanceMoments
