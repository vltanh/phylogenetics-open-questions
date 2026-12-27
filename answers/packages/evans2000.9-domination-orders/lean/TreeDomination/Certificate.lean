module

public import TreeDomination.Examples
public import TreeDomination.CountModel

@[expose] public section

namespace TreeDomination

open scoped BigOperators

private theorem rational_kernel :
    (∀ a b, 0 ≤ uvKernel a b) ∧ (∀ a, ∑ b, uvKernel a b = 1) ∧
      ∀ s b, ∑ a, uRows s a * uvKernel a b = vRows s b := by
  decide +kernel

/-- The exact posterior-class channels at correlation one half admit an explicit garbling. -/
theorem equal_depth_posterior_kernel :
    Blackwell (fun s a => (uCountRows s a : ℝ)) (fun s b => (vCountRows s b : ℝ)) := by
  simp only [count_rows_agree.2.2.1,count_rows_agree.2.2.2]
  obtain ⟨hPositive,hRow,hMaps⟩ := rational_kernel
  refine ⟨fun a b => (uvKernel a b : ℝ),?_,?_,?_⟩
  · intro a b
    change (0 : ℝ) ≤ (uvKernel a b : ℝ)
    exact_mod_cast hPositive a b
  · intro a
    change ∑ b, (uvKernel a b : ℝ) = 1
    exact_mod_cast hRow a
  · intro s b
    change ∑ a, (uRows s a : ℝ) * (uvKernel a b : ℝ) = (vRows s b : ℝ)
    exact_mod_cast hMaps s b

/-- The uniform-label witness has more no-hit mass for the garbling's source tree. -/
theorem equal_depth_path_witness : noHit 2 ^ 4 < noHit 3 * noHit 1 ^ 5 := by
  norm_num [noHit]


private def rationalHinge {A : Type} [Fintype A] (p : Bool → A → ℚ) (t : ℚ) : ℚ :=
  (∑ x, max 0 (|p true x - p false x| - t * (p true x + p false x))) / 2

private theorem cast_rationalHinge {A : Type} [Fintype A] (p : Bool → A → ℚ) (t : ℚ) :
    (rationalHinge p t : ℝ) = hinge (fun s a => (p s a : ℝ)) (t : ℝ) := by
  unfold rationalHinge hinge
  push_cast
  rfl

/-- At correlation one half neither equal-depth posterior-class channel garbles to the other. -/
theorem first_posterior_incomparable :
    ¬ Blackwell (fun s a => (pCountRows s a : ℝ)) (fun s b => (qCountRows s b : ℝ)) ∧
    ¬ Blackwell (fun s b => (qCountRows s b : ℝ)) (fun s a => (pCountRows s a : ℝ)) := by
  simp only [count_rows_agree.1,count_rows_agree.2.1]
  have h₁ : rationalHinge pRows (2 / 5) < rationalHinge qRows (2 / 5) := by decide +kernel
  have h₂ : rationalHinge qRows (16 / 25) < rationalHinge pRows (16 / 25) := by decide +kernel
  have c₁ : ((rationalHinge pRows (2 / 5) : ℚ) : ℝ) <
      ((rationalHinge qRows (2 / 5) : ℚ) : ℝ) := by exact_mod_cast h₁
  have c₂ : ((rationalHinge qRows (16 / 25) : ℚ) : ℝ) <
      ((rationalHinge pRows (16 / 25) : ℚ) : ℝ) := by exact_mod_cast h₂
  simp only [cast_rationalHinge] at c₁ c₂
  exact ⟨fun h => c₁.not_ge (blackwell_hinge_monotone h _),
    fun h => c₂.not_ge (blackwell_hinge_monotone h _)⟩

end TreeDomination
