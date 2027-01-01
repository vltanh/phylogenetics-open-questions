module

public import NNISPRGap.Model
public import NNISPRGap.Bath

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Theorem B** (`ext:metropolis`). Symmetry of uniform regrafting and probability of proposing an improvement. -/
theorem uniform_proposal {Ω : Type} [Fintype Ω] {n : ℕ} {k : Finset Ω → ℝ}
    (hn : 0 < n) (hk : blocks n k) :
    stochastic (proposal k) ∧ (∀ x y, proposal k x y = proposal k y x) ∧
    ∀ x y, share k x y → 1/(8*(n:ℝ)^2) ≤ proposal k x y := by
  have hw : ∀ _ : Ω, (0:ℝ) < 1 := fun _ => zero_lt_one
  refine ⟨(heat_chain hw hk).1,?_,?_⟩
  · intro x y
    unfold proposal heat
    apply Finset.sum_congr rfl
    intro B _
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [mass,hx,hy]
  intro x y h
  obtain ⟨B,hx,hB,hy⟩ := h
  obtain ⟨hl,hu⟩ := hk.2.2 B hB
  unfold proposal heat
  apply le_trans _ (Finset.single_le_sum (f := fun C : Finset Ω =>
    if x ∈ C then k C * mass (fun _ => 1) C y else 0) (fun C _ => ?_) (Finset.mem_univ B))
  · simp only [mass,ite_eq_left hx,ite_eq_left hy,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hp : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨x,hx⟩
    have hu' : (B.card:ℝ) ≤ 2*n := by exact_mod_cast hu
    calc
      _ = 1 / (4*(n:ℝ)) * (1/(2*n)) := by field_simp; ring
      _ ≤ _ := mul_le_mul hl (one_div_le_one_div_of_le hp hu') (by positivity) hB.le
  · exact ite_nonneg (mul_nonneg (hk.1 _) (by unfold mass; split <;> positivity)) le_rfl


end NNISPRGap
