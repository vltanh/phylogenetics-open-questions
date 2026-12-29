import HeterogeneousBootstrap.Laws

noncomputable section
attribute [local instance] Classical.dec
open scoped BigOperators

namespace HeterogeneousBootstrap

theorem overlap_nonneg {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp : IsLaw p) (hq : IsLaw q) : 0 ≤ overlap p q := by
  exact Finset.sum_nonneg fun a _ => le_min (hp.1 a) (hq.1 a)

theorem overlap_le_one {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp : IsLaw p) : overlap p q ≤ 1 := by
  calc
    overlap p q ≤ ∑ a, p a := Finset.sum_le_sum fun a _ => min_le_left _ _
    _ = 1 := hp.2

theorem tv_bounds {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp : IsLaw p) (hq : IsLaw q) : 0 ≤ tv p q ∧ tv p q ≤ 1 := by
  have h0 := overlap_nonneg p q hp hq
  have h1 := overlap_le_one p q hp
  unfold tv
  constructor <;> linarith

theorem tv_eq_half_l1 {α : Type*} [Fintype α]
    (p q : α → ℝ) (hp : IsLaw p) (hq : IsLaw q) :
    tv p q = (∑ a, |p a - q a|) / 2 := by
  have habs (a : α) : |p a - q a| = p a + q a - 2 * min (p a) (q a) := by
    rcases le_total (p a) (q a) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hs : (∑ a, |p a - q a|) = 2 - 2 * overlap p q := by
    simp_rw [habs, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hp.2, hq.2]
    unfold overlap
    ring
  unfold tv
  linarith

/-- A bounded support functional cannot change by more than total variation. -/
theorem test_gap_le_tv {α : Type*} [Fintype α]
    (p q h : α → ℝ) (hp : IsLaw p) (hq : IsLaw q) (hh : BoundedTest h) :
    |expectation p h - expectation q h| ≤ tv p q := by
  let c : α → ℝ := fun a => min (p a) (q a)
  let A : ℝ := ∑ a, (p a - c a) * h a
  let B : ℝ := ∑ a, (q a - c a) * h a
  have hpa (a : α) : 0 ≤ p a - c a := sub_nonneg.mpr (min_le_left _ _)
  have hqa (a : α) : 0 ≤ q a - c a := sub_nonneg.mpr (min_le_right _ _)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => mul_nonneg (hpa a) (hh a).1
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => mul_nonneg (hqa a) (hh a).1
  have hA : A ≤ tv p q := by
    calc
      A ≤ ∑ a, (p a - c a) := Finset.sum_le_sum fun a _ =>
        mul_le_of_le_one_right (hpa a) (hh a).2
      _ = tv p q := by simp only [Finset.sum_sub_distrib, hp.2, tv, overlap, c]
  have hB : B ≤ tv p q := by
    calc
      B ≤ ∑ a, (q a - c a) := Finset.sum_le_sum fun a _ =>
        mul_le_of_le_one_right (hqa a) (hh a).2
      _ = tv p q := by simp only [Finset.sum_sub_distrib, hq.2, tv, overlap, c]
  have heq : expectation p h - expectation q h = A - B := by
    simp only [A, B, expectation, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [heq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tensor_overlap_lower {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : (i : ι) → α i → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hq : ∀ i, IsLaw (q i)) :
    (∏ i, overlap (p i) (q i)) ≤ overlap (tensor p) (tensor q) := by
  classical
  unfold overlap
  rw [Fintype.prod_sum]
  apply Finset.sum_le_sum
  intro x _
  apply le_min
  · exact Finset.prod_le_prod₀
      (fun i _ => le_min ((hp i).1 (x i)) ((hq i).1 (x i)))
      (fun i _ => min_le_left _ _)
  · exact Finset.prod_le_prod₀
      (fun i _ => le_min ((hp i).1 (x i)) ((hq i).1 (x i)))
      (fun i _ => min_le_right _ _)

theorem product_sensitivity {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : (i : ι) → α i → ℝ)
    (h : ((i : ι) → α i) → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hq : ∀ i, IsLaw (q i))
    (hh : BoundedTest h) :
    |expectation (tensor p) h - expectation (tensor q) h| ≤
      radius (fun i => tv (p i) (q i)) := by
  have hb := test_gap_le_tv (tensor p) (tensor q) h
    (tensor_isLaw p hp) (tensor_isLaw q hq) hh
  have ho := tensor_overlap_lower p q hp hq
  have hr : radius (fun i => tv (p i) (q i)) = 1 - ∏ i, overlap (p i) (q i) := by
    simp only [radius, tv, sub_sub_cancel]
  rw [hr]
  unfold tv at hb
  linarith

theorem radius_sensitivity {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : (i : ι) → α i → ℝ)
    (h : ((i : ι) → α i) → ℝ) (ε : ι → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hq : ∀ i, IsLaw (q i))
    (hh : BoundedTest h) (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    (hδ : ∀ i, tv (p i) (q i) ≤ ε i) :
    |expectation (tensor p) h - expectation (tensor q) h| ≤ radius ε := by
  have hb := product_sensitivity p q h hp hq hh
  have hm : (∏ i, (1 - ε i)) ≤ (∏ i, (1 - tv (p i) (q i))) := by
    exact Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hε1 i))
      (fun i _ => sub_le_sub_left (hδ i) 1)
  unfold radius at hb ⊢
  linarith

theorem support_interval {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p q : (i : ι) → α i → ℝ)
    (h : ((i : ι) → α i) → ℝ) (ε : ι → ℝ)
    (hp : ∀ i, IsLaw (p i)) (hq : ∀ i, IsLaw (q i))
    (hh : BoundedTest h) (hε0 : ∀ i, 0 ≤ ε i) (hε1 : ∀ i, ε i ≤ 1)
    (hδ : ∀ i, tv (p i) (q i) ≤ ε i) :
    max 0 (expectation (tensor p) h - radius ε) ≤ expectation (tensor q) h ∧
      expectation (tensor q) h ≤ min 1 (expectation (tensor p) h + radius ε) := by
  have hg := abs_le.mp (radius_sensitivity p q h ε hp hq hh hε0 hε1 hδ)
  have hqrange := expectation_bounds (tensor q) h (tensor_isLaw q hq) hh
  constructor
  · exact max_le hqrange.1 (by linarith [hg.2])
  · exact le_min hqrange.2 (by linarith [hg.1])

end HeterogeneousBootstrap
