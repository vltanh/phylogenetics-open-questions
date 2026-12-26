module
public import JointNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

private theorem inclusive (p s : X → ℝ) (c : ℝ) :
    tails p s c + ties p s c = ∑ x with c ≤ s x, p x := by
  unfold tails ties
  rw [sum_filter, sum_filter, ← sum_add_distrib, sum_filter]
  apply sum_congr rfl
  intro x _
  rcases lt_trichotomy (s x) c with h | h | h
  · simp [h.not_ge, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.le, h.ne']

theorem cutoff (p s : X → ℝ) (hp : law p) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c, (∃ x, s x = c) ∧ tails p s c ≤ α ∧ α < tails p s c + ties p s c := by
  have nonempty (A : Finset X) (h : α < ∑ y ∈ A, p y) : A.Nonempty := by
    by_contra! hempty
    rw [hempty, sum_empty] at h
    exact ha.asymm h
  let heavy := univ.filter fun x => α < ∑ y with s x ≤ s y, p y
  have exists_heavy : heavy.Nonempty := by
    obtain ⟨x, hx, low⟩ := exists_min_image univ s (nonempty univ (hp.2.symm ▸ hb))
    refine ⟨x, mem_filter.mpr ⟨hx, ?_⟩⟩
    rw [filter_true_of_mem low, hp.2]
    exact hb
  obtain ⟨x, hx, high⟩ := exists_max_image heavy s exists_heavy
  refine ⟨s x, ⟨x, rfl⟩, ?_, ?_⟩
  · by_contra! large
    unfold tails at large
    obtain ⟨y, hy, low⟩ := exists_min_image _ s (nonempty _ large)
    have above := (mem_filter.mp hy).2
    have aligned : (univ.filter fun z => s x < s z) = univ.filter fun z => s y ≤ s z := by
      ext z
      exact ⟨fun hz => mem_filter.mpr ⟨mem_univ z, low z hz⟩,
        fun hz => mem_filter.mpr ⟨mem_univ z, above.trans_le (mem_filter.mp hz).2⟩⟩
    rw [aligned] at large
    exact above.not_ge (high y (mem_filter.mpr ⟨mem_univ y, large⟩))
  · rw [inclusive]
    exact (mem_filter.mp hx).2

theorem size_test (p s : X → ℝ) (c r : ℝ) :
    mean p (test s c r) = tails p s c + r * ties p s c := by
  unfold mean tails ties
  rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases lt_trichotomy (s x) c with h | h | h
  · simp [test, h.not_gt, h.ne]
  · simp [test, h, mul_comm]
  · simp [test, h, h.ne']

theorem calibrate (p s : X → ℝ) (hp : law p) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c r, (∃ x, s x = c) ∧ threshold s (test s c r) c ∧ mean p (test s c r) = α := by
  obtain ⟨c, hc, lo, hi⟩ := cutoff p s hp α ha hb
  have pos : 0 < ties p s c := by linarith
  let r := (α - tails p s c) / ties p s c
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr lo) pos.le, (div_le_one pos).mpr (by linarith)⟩
  refine ⟨c, r, hc, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    unfold test
    split
    · simp
    · split
      · exact hr
      · simp
  · intro x h
    simp [test, h]
  · intro x h
    simp [test, h.not_gt, h.ne]
  · rw [size_test, show r * ties p s c = α - tails p s c from div_mul_cancel₀ _ pos.ne']
    exact add_sub_cancel _ _

end JointNeutrality
