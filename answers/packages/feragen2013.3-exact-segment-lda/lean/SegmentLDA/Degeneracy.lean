import SegmentLDA.Algebra

namespace SegmentLDA
open scoped BigOperators

 theorem mean_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    mean (fun _ : ι => c) = c := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn]

 theorem scatter_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    scatter (fun _ : ι => c) = 0 := by
  simp [scatter, mean_const]

 theorem scatter_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) : scatter x = 0 ↔ ∀ i, x i = mean x := by
  constructor
  · intro h i
    have ht : (x i - mean x) ^ 2 ≤ scatter x := by
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j - mean x)) (Finset.mem_univ i)
    rw [h] at ht
    nlinarith [sq_nonneg (x i - mean x)]
  · intro h
    unfold scatter
    simp [h]

 theorem perfect_iff_constants {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) :
    PerfectSeparation x y ↔ ∃ a b : ℝ, a ≠ b ∧ (∀ i, x i = a) ∧ (∀ j, y j = b) := by
  constructor
  · intro h
    have hx := scatter_nonneg x
    have hy := scatter_nonneg y
    have h0 := h.1
    have sx : scatter x = 0 := by linarith
    have sy : scatter y = 0 := by linarith
    refine ⟨mean x, mean y, ?_, (scatter_zero_iff x).mp sx, (scatter_zero_iff y).mp sy⟩
    intro heq
    exact h.2 (by simp [contrast, heq])
  · rintro ⟨a,b,hab,hx,hy⟩
    have ex : x = fun _ => a := funext hx
    have ey : y = fun _ => b := funext hy
    rw [ex, ey]
    constructor
    · simp [scatter_const]
    · simpa [contrast, mean_const, sub_ne_zero] using hab

 theorem separating_cut {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (a b : ℝ) (hab : a < b)
    (hx : ∀ i, x i ≤ a) (hy : ∀ j, b ≤ y j) :
    PerfectSeparation (fun i => clip a b (x i)) (fun j => clip a b (y j)) := by
  apply (perfect_iff_constants _ _).2
  exact ⟨a,b,ne_of_lt hab,fun i => clip_left a b (x i) hab.le (hx i),
    fun j => clip_right a b (y j) hab.le (hy j)⟩

 theorem overlap_forbids_perfect {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (i₀ i₁ : ι) (j₀ j₁ : κ) (c : ℝ)
    (hx₀ : x i₀ ≤ c) (hx₁ : c ≤ x i₁) (hy₀ : y j₀ ≤ c) (hy₁ : c ≤ y j₁) :
    ¬ PerfectSeparation x y := by
  intro h
  obtain ⟨a,b,hab,hx,hy⟩ := (perfect_iff_constants x y).mp h
  apply hab
  rw [hx i₀] at hx₀
  rw [hx i₁] at hx₁
  rw [hy j₀] at hy₀
  rw [hy j₁] at hy₁
  linarith

end SegmentLDA
