module
public import BNNICertificates.Norm
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

theorem neighbor.cost (h : neighbor n F G) (ha : a ⊆ «universe» n)
    (same : ∀ i ∈ a, ∀ j ∈ a, 0 ≤ change F G i j) :
    gain n F G (cut a) ≤ 0 := by
  rw [gain_cut F G ha]
  refine sum_nonpos fun i hi => ?_
  have z := sum_sdiff (f := change F G i) ha
  rw [h.row (ha hi)] at z
  linarith [sum_nonneg (s := a) (f := change F G i) (same i hi)]

theorem Swap.compatible (w : Swap F G s t) (h : neighbor n F G)
    (A : Topology) (hA : binary n A) (hs : s ∈ A) (ha : a ∈ A) :
    gain n F G (cut a) ≤ 0 := by
  have sub := (hA.2.2.1 _ ha).1
  rcases hA.2.2.2 a ha s hs with u|u|u
  · exact h.cost sub fun _ hi _ hj => w.same (iff_of_true (u hi) (u hj))
  · have eq : gain n F G (cut a) = gain n F G (cut («universe» n \ a)) := by
      rw [gain_eq,gain_eq]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      simp [cut,hi,(mem_filter.mp hj).1,not_iff_not]
    rw [eq]
    exact h.cost sdiff_subset fun _ hi _ hj =>
      w.same (iff_of_false (mt (@u _) (mem_sdiff.mp hi).2) (mt (@u _) (mem_sdiff.mp hj).2))
  exact h.cost sub fun _ hi _ hj =>
    w.same (iff_of_false (disjoint_left.mp u hi) (disjoint_left.mp u hj))

theorem Swap.perturb (w : Swap F G s t) (h : neighbor n F G)
    {D E : Matrix} {δ : ℝ} (he : close n D E δ) :
    gain n F G D - gain n F G E ≤ δ * (-2 * gain n F G (cut s)) := by
  rw [← w.norm h,gain_eq,gain_eq]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [← mul_sub]
  have e := he i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  apply le_trans (le_abs_self _)
  rw [abs_mul,mul_comm δ]
  exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

theorem neighbor.stable (h : neighbor n F G) {D E : Matrix} {δ : ℝ} (he : close n D E δ) :
    gain n F G D - gain n F G E ≤ δ := by
  obtain ⟨s,t,w⟩ := h.swap
  have nonneg : 0 ≤ δ := (abs_nonneg _).trans (he 0 h.1.anchor 1
    (mem_range.mpr (by have := h.1.1; omega)) Nat.zero_lt_one)
  exact (w.perturb h he).trans ((mul_le_mul_of_nonneg_left (w.unit h) nonneg).trans_eq (mul_one _))

theorem preserveSplit (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ)
    (hδ : δ < μ / 2) (hs : step n D W V) : W ∩ T ⊆ V := by
  obtain ⟨h,lt⟩ := hs
  obtain ⟨s,t,w⟩ := h.swap
  intro u hu
  obtain ⟨uw,ut⟩ := mem_inter.mp hu
  by_contra bad
  have eq : u = s := mem_singleton.mp (w.1 ▸ (mem_sdiff.mpr ⟨uw,bad⟩ : u ∈ W \ V))
  subst u
  have sign := w.compatible h T hT ut ut
  have bound : gain n W V (trueDistance T ℓ p) ≤ μ * gain n W V (cut s) := by
    rw [h.additive,← add_sum_erase _ _ ut]
    have z : (∑ a ∈ T.erase s, ℓ a * gain n W V (cut a)) ≤ 0 := by
      apply sum_nonpos
      intro a ha
      have hv := (mem_erase.mp ha).2
      exact mul_nonpos_of_nonneg_of_nonpos (hm.le.trans (hl _ hv)) (w.compatible h T hT ut hv)
    exact (add_le_of_nonpos_right z).trans (mul_le_mul_of_nonpos_right (hl _ ut) sign)
  have z := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ μ - 2 * δ by linarith) sign
  have gainpos : 0 < gain n W V D := sub_pos.mpr lt
  linarith [w.perturb h herr]

end BNNICertificates
