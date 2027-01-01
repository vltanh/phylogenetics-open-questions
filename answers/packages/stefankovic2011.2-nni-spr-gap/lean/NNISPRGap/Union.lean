module

public import NNISPRGap.Failures
public import NNISPRGap.Chernoff

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

theorem chance_mono {X : Type} [Fintype X] {p : Distribution X} (hp : pmf p)
    {A B : X → Prop} (h : ∀ x, A x → B x) :
    chance p A ≤ chance p B := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : A x
  · rw [ite_eq_left hx, ite_eq_left (h x hx)]
  · rw [ite_eq_right hx]
    exact ite_nonneg (hp.1 x) le_rfl

theorem chance_or {X : Type} [Fintype X] {p : Distribution X} (hp : pmf p)
    (A B : X → Prop) :
    chance p (fun x => A x ∨ B x) ≤ chance p A + chance p B := by
  unfold chance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB, hp.1 x]

theorem chance_exists {X R : Type} [Fintype X] [Fintype R] {p : Distribution X} (hp : pmf p)
    (A : R → X → Prop) :
    chance p (fun x => ∃ i, A i x) ≤ ∑ i, chance p (A i) := by
  unfold chance
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hpos (i : R) (_ : i ∈ Finset.univ) :
      0 ≤ if A i x then p x else 0 := ite_nonneg (hp.1 x) le_rfl
  by_cases hx : ∃ i, A i x
  · rw [ite_eq_left hx]
    obtain ⟨i, hi⟩ := hx
    simpa only [ite_eq_left hi] using Finset.single_le_sum hpos (Finset.mem_univ i)
  · rw [ite_eq_right hx]
    exact Finset.sum_nonneg hpos

end NNISPRGap
