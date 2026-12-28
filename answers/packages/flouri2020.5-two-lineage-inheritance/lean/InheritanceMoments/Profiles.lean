module

public import InheritanceMoments.Sites

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem root_character {J : Type*} [Fintype J] [DecidableEq J] (k : J → DNA) :
    (∑ x, pattern k x) / 4 ^ Fintype.card J =
      if ∀ i, k i = neutral then 1 else 0 := by
  rw [uniform_root]
  split <;> simp

theorem forced_mode (x y : DNA) : combine x y = neutral ↔ y = x := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> simp [combine, neutral]

theorem profile_sum {I P : Type*} [Fintype I] [DecidableEq P]
    (tag : I → P) (w : I → ℝ) (v : P → ℝ) :
    ∑ i, w i * v (tag i) =
    ∑ p ∈ Finset.univ.image tag, (∑ i with tag i = p, w i) * v p := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := tag) (t := Finset.univ.image tag) (fun i hi => Finset.mem_image_of_mem tag hi)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem profile_convolution {I J P : Type*} [Fintype I] [Fintype J] [Add P]
    [DecidableEq P] (a : I → P) (b : J → P) (u : I → ℝ) (w : J → ℝ) (v : P → ℝ) :
    ∑ i, ∑ j, (u i * w j) * v (a i + b j) =
    ∑ p ∈ Finset.univ.image a, ∑ q ∈ Finset.univ.image b,
      ((∑ i with a i = p, u i) * ∑ j with b j = q, w j) * v (p+q) := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [profile_sum a u (fun p => ∑ j, w j * v (p+b j))]
  apply Finset.sum_congr rfl
  intro p _
  rw [profile_sum b w (fun q => v (p+q))]

end

end InheritanceMoments
