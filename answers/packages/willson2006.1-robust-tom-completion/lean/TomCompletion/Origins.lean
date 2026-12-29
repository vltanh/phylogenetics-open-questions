module

public import TomCompletion.Order
public import Mathlib.Order.Atoms
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace TomCompletion
open scoped BigOperators

theorem originDistance_eq {V : Type*} [SemilatticeInf V] [Fintype V] (h : V → ℝ) (v w : V) :
    originDistance h v w = distance (depth h) v w := by
  classical
  have hpoint (u : V) :
      (if (u ≤ v ∧ ¬ u ≤ w) ∨ (u ≤ w ∧ ¬ u ≤ v) then h u else 0) =
        (if u ≤ v then h u else 0) + (if u ≤ w then h u else 0) -
        ((if u ≤ v ⊓ w then h u else 0) + (if u ≤ v ⊓ w then h u else 0)) := by
    by_cases hv : u ≤ v <;> by_cases hw : u ≤ w <;> simp [hv, hw, le_inf_iff]
  unfold originDistance distance depth
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem depth_bot {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] (h : V → ℝ) (h0 : h ⊥ = 0) : depth h ⊥ = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro u hu
  by_cases hle : u ≤ ⊥
  · have heq : u = ⊥ := le_bot_iff.mp hle
    simp [heq, h0]
  · simp [hle]

/-- A zero-weight hybrid is still separated from every strict ancestor. -/
theorem positive_witness {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {h : V → ℝ} (hT : TomOrigins h)
    {u v : V} (huv : u < v) : ∃ w, w ≤ v ∧ ¬ w ≤ u ∧ 0 < h w := by
  have hv : v ≠ ⊥ := ne_bot_of_gt (lt_of_le_of_lt bot_le huv)
  rcases hT.2.2 v hv with ⟨hpos, _⟩ | ⟨p, q, hpq, hp, hq⟩
  · exact ⟨v, le_rfl, not_le_of_gt huv, hpos⟩
  · by_cases hpu : p ≤ u
    · have hqu : ¬ q ≤ u := by
        intro hqu
        have hup : u = p := (hpq.2.1.eq_or_eq hpu huv.le).resolve_right huv.ne
        have huq : u = q := (hpq.2.2.1.eq_or_eq hqu huv.le).resolve_right huv.ne
        exact hpq.1 (hup.symm.trans huq)
      exact ⟨q, hpq.2.2.1.le, hqu, hq⟩
    · exact ⟨p, hpq.2.1.le, hpu, hp⟩

theorem depth_rankGap {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V] {h : V → ℝ} {δ : ℝ}
    (hT : TomOrigins h) (hδ : PositiveGap h δ) : RankGap (depth h) δ := by
  classical
  intro u v huv
  obtain ⟨w, hwv, hwu, hwpos⟩ := positive_witness hT huv
  have hpoint (s : V) :
      0 ≤ (if s ≤ v then h s else 0) - (if s ≤ u then h s else 0) := by
    by_cases hsu : s ≤ u
    · simp [hsu, hsu.trans huv.le]
    · by_cases hsv : s ≤ v
      · simpa [hsu, hsv] using hT.2.1 s
      · simp [hsu, hsv]
  have hw : h w ≤ depth h v - depth h u := by
    calc
      h w = (if w ≤ v then h w else 0) - (if w ≤ u then h w else 0) := by
        simp [hwv, hwu]
      _ ≤ ∑ s, ((if s ≤ v then h s else 0) - (if s ≤ u then h s else 0)) :=
        Finset.single_le_sum (fun s _ => hpoint s) (Finset.mem_univ w)
      _ = depth h v - depth h u := by rw [Finset.sum_sub_distrib]; rfl
  exact (hδ w hwpos).trans hw

theorem one_parent_ancestors {V : Type*} [SemilatticeInf V] [Fintype V] {p v : V} (hp : OneParent p v) (u : V) :
    u ≤ v ↔ u = v ∨ u ≤ p := by
  constructor
  · intro huv
    by_cases heq : u = v
    · exact Or.inl heq
    · obtain ⟨s, hus, hsv⟩ := exists_le_covBy_of_lt (lt_of_le_of_ne huv heq)
      exact Or.inr ((hp.2 s hsv) ▸ hus)
  · rintro (rfl | hup)
    · exact le_rfl
    · exact hup.trans hp.1.le

theorem two_parent_ancestors {V : Type*} [SemilatticeInf V] [Fintype V] {p q v : V} (hpq : TwoParents p q v) (u : V) :
    u ≤ v ↔ u = v ∨ u ≤ p ∨ u ≤ q := by
  constructor
  · intro huv
    by_cases heq : u = v
    · exact Or.inl heq
    · obtain ⟨s, hus, hsv⟩ := exists_le_covBy_of_lt (lt_of_le_of_ne huv heq)
      rcases hpq.2.2.2 s hsv with h | h
      · exact Or.inr (Or.inl (h ▸ hus))
      · exact Or.inr (Or.inr (h ▸ hus))
  · rintro (rfl | hup | huq)
    · exact le_rfl
    · exact hup.trans hpq.2.1.le
    · exact huq.trans hpq.2.2.1.le

theorem sum_indicator {V : Type*} [SemilatticeInf V] [Fintype V] [DecidableEq V] (v : V) (a : ℝ) : (∑ u, if u = v then a else 0) = a := by
  classical
  rw [Finset.sum_eq_single v]
  · simp
  · intro u hu huv; simp [huv]
  · simp

theorem one_parent_origin {V : Type*} [SemilatticeInf V] [Fintype V] (h : V → ℝ) {p v : V} (hp : OneParent p v) :
    h v = depth h v - depth h p := by
  classical
  have hpoint (u : V) : (if u ≤ v then h u else 0) =
      (if u = v then h v else 0) + (if u ≤ p then h u else 0) := by
    by_cases heq : u = v
    · subst u
      simp [not_le_of_gt hp.1.lt]
    · by_cases huv : u ≤ v
      · have hup := ((one_parent_ancestors hp u).mp huv).resolve_left heq
        simp [heq, huv, hup]
      · have hup : ¬ u ≤ p := fun h => huv (h.trans hp.1.le)
        simp [heq, huv, hup]
  have hs : depth h v = h v + depth h p := by
    unfold depth
    simp_rw [hpoint, Finset.sum_add_distrib]
    rw [sum_indicator]
  linarith

theorem two_parent_origin {V : Type*} [SemilatticeInf V] [Fintype V] (h : V → ℝ) {p q v : V} (hpq : TwoParents p q v) :
    h v = depth h v - depth h p - depth h q + depth h (p ⊓ q) := by
  classical
  have hpoint (u : V) : (if u ≤ v then h u else 0) =
      (if u = v then h v else 0) + (if u ≤ p then h u else 0) +
        (if u ≤ q then h u else 0) - (if u ≤ p ⊓ q then h u else 0) := by
    by_cases heq : u = v
    · subst u
      simp [not_le_of_gt hpq.2.1.lt, not_le_of_gt hpq.2.2.1.lt, le_inf_iff]
    · have hc := two_parent_ancestors hpq u
      by_cases hup : u ≤ p <;> by_cases huq : u ≤ q <;>
        simp_all [le_inf_iff]
  have hs : depth h v = h v + depth h p + depth h q - depth h (p ⊓ q) := by
    unfold depth
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_indicator]
  linarith

theorem clipped_error {x y e : ℝ} (hy : 0 ≤ y) (he : |x-y| ≤ e) :
    |clipped x - y| ≤ e := by
  by_cases hx : 0 ≤ x
  · simpa [clipped, max_eq_right hx] using he
  · obtain ⟨h₁, h₂⟩ := abs_le.mp he
    rw [clipped, max_eq_left (le_of_not_ge hx)]
    apply abs_le.mpr
    constructor <;> linarith

theorem one_parent_weight_error {V : Type*} [SemilatticeInf V] [Fintype V] {h Hhat : V → ℝ} {η : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ η) {p v : V}
    (hp : OneParent p v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p) - h v| ≤ 2 * η := by
  apply clipped_error hv
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp (hH v)
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp (hH p)
  have heq := one_parent_origin h hp
  apply abs_le.mpr
  constructor <;> linarith

theorem two_parent_weight_error {V : Type*} [SemilatticeInf V] [Fintype V] {h Hhat : V → ℝ} {η : ℝ}
    (hH : ∀ v, |Hhat v - depth h v| ≤ η) {p q v : V}
    (hpq : TwoParents p q v) (hv : 0 ≤ h v) :
    |clipped (Hhat v - Hhat p - Hhat q + Hhat (p ⊓ q)) - h v| ≤ 4 * η := by
  apply clipped_error hv
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp (hH v)
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp (hH p)
  obtain ⟨hq₁, hq₂⟩ := abs_le.mp (hH q)
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp (hH (p ⊓ q))
  have heq := two_parent_origin h hpq
  apply abs_le.mpr
  constructor <;> linarith

end TomCompletion
