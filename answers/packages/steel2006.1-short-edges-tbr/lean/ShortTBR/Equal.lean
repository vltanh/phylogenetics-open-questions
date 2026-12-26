module
public import ShortTBR.Vertices
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

variable {a b c d h p x y : ℝ}

theorem stable (hy : 0 < y) (ha : Triangle y a b) (hc : Triangle y c d) :
    base y < getS a b c d ∧ fixed y + slope y * (getS a b c d - base y) ≤
      getD (corr y) a b c d := by
  have fB := extend hy ha (corner_BB hy) (corner_BQ hy) (corner_BT hy)
  have fQ := extend hy ha (mirror (corner_BQ hy)) (corner_QQ hy) (corner_QT hy)
  have fT := extend hy ha (mirror (corner_BT hy)) (mirror (corner_QT hy)) (corner_TT hy).1
  have r := extend hy hc (mirror fB.1) (mirror fQ.1) (mirror fT.1)
  have t := fT.2 (corner_TT hy).2
  have u := r.2 (by unfold getS at *; linarith)
  have v := r.1.2
  unfold spare at v
  exact ⟨sub_pos.mp u, by linarith⟩

theorem pairS (p : ℝ) (t u : Fringe) : present (.fork p t u) =
    getS (present t) (delta t) (present u) (delta u) := by
  unfold delta present
  rw [fork_a]
  unfold getS amb
  ring

theorem pairD (p : ℝ) (t u : Fringe) : delta (.fork p t u) =
    getD (1-2*p) (present t) (delta t) (present u) (delta u) := by
  unfold delta present
  rw [fork_a,fork_w]
  unfold getD err amb raw
  ring

theorem triangle (hy : 0 < y) (hp : 1-2*p = corr y) {t : Fringe}
    (ht : within p p t) : Triangle y (present t) (delta t) := by
  obtain ⟨_,hs,hl,hx,hh⟩ := limits hy
  have hp₀ : 0 ≤ p := by linarith
  have hp' : p ≤ 1/2 := by linarith
  induction t with
  | tip r =>
    have e := le_antisymm ht.2 ht.1
    simp only [Triangle, delta, present, tip_a, tip_w, e, sub_zero, hp, mul_one, slope_eq hy]
    exact ⟨hs, le_rfl, by linarith⟩
  | fork r t u ih jh =>
    have upper := ceiling ht hp₀ hp'
    obtain ⟨hr,hr',ht,hu⟩ := ht
    have e := le_antisymm hr' hr
    subst r
    have z := stable hy (ih ht) (jh hu)
    refine ⟨by rw [pairS]; exact z.1,?_,by rw [pairS,pairD,hp]; exact z.2⟩
    rw [← hp]
    unfold delta
    linarith

theorem bias_eq (t : Fringe) (h : 0 < present t) :
    present t * bias t = delta t := by
  unfold bias delta
  field_simp

theorem inner (hy : 0 < y) (hp : 1-2*p = corr y) {t : Fringe}
    (ht : within p p t) :
    base y < present t ∧ low y < bias t ∧ bias t ≤ corr y := by
  obtain ⟨hs,hu,hd⟩ := triangle hy hp ht
  have s := (limits hy).1.trans hs
  have q := mul_lt_mul_of_pos_right (slope_gt hy) (sub_pos.mpr hs)
  unfold fixed at hd
  refine ⟨hs, (mul_lt_mul_iff_right₀ s).mp ?_, (mul_le_mul_iff_right₀ s).mp ?_⟩
  · rw [bias_eq t s]; linarith
  · rw [bias_eq t s,mul_comm]; exact hu

end ShortTBR
