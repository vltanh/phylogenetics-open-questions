import DivergingKmers.Defs

noncomputable section
open scoped BigOperators
namespace DivergingKmers
variable {Ω I : Type*} [Fintype Ω] [Fintype I]

theorem expect_const (P : FiniteLaw Ω) (c : ℝ) : expect P (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, P.normalized]

theorem expect_add (P : FiniteLaw Ω) (f g : Ω → ℝ) :
    expect P (fun ω => f ω + g ω) = expect P f + expect P g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (P : FiniteLaw Ω) (f g : Ω → ℝ) :
    expect P (fun ω => f ω - g ω) = expect P f - expect P g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_smul (P : FiniteLaw Ω) (c : ℝ) (f : Ω → ℝ) :
    expect P (fun ω => c * f ω) = c * expect P f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expect_sum (P : FiniteLaw Ω) (f : I → Ω → ℝ) :
    expect P (fun ω => ∑ i, f i ω) = ∑ i, expect P (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_nonnegative (P : FiniteLaw Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ expect P f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (P.nonnegative ω) (hf ω)

theorem second_central_moment (P : FiniteLaw Ω) (f : Ω → ℝ) :
    variance P f = expect P (fun ω => f ω ^ 2) - (expect P f)^2 := by
  unfold variance
  have heq : (fun ω => (f ω-expect P f)^2) =
      (fun ω => f ω^2 - (2*expect P f)*f ω + (expect P f)^2) := by
    funext ω; ring
  rw [heq, expect_add, expect_sub, expect_smul, expect_const]
  ring

theorem finite_chebyshev (P : FiniteLaw Ω) (f : Ω → ℝ) (μ ε : ℝ) (hε : 0 < ε) :
    eventMass P (fun ω => ε ≤ |f ω-μ|) ≤
      expect P (fun ω => (f ω-μ)^2) / ε^2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  unfold eventMass expect
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω hω
  by_cases h : ε ≤ |f ω-μ|
  · simp only [if_pos h]
    have hsq : ε^2 ≤ (f ω-μ)^2 := by
      have hh := mul_self_le_mul_self hε.le h
      simpa [sq_abs, pow_two] using hh
    exact mul_le_mul_of_nonneg_left hsq (P.nonnegative ω)
  · simp only [if_neg h, zero_mul]
    exact mul_nonneg (P.nonnegative ω) (sq_nonneg _)

theorem event_mono (P : FiniteLaw Ω) (E F : Ω → Prop)
    (h : ∀ ω, E ω → F ω) : eventMass P E ≤ eventMass P F := by
  classical
  apply Finset.sum_le_sum
  intro ω _
  by_cases he : E ω
  · simp [he, h ω he]
  · simp only [he, if_false]
    split_ifs <;> first | exact P.nonnegative ω | rfl

theorem event_union (P : FiniteLaw Ω) (E F : Ω → Prop) :
    eventMass P (fun ω => E ω ∨ F ω) ≤ eventMass P E + eventMass P F := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases he : E ω <;> by_cases hf : F ω <;>
    simp [he,hf, P.nonnegative ω]

theorem event_family_union (P : FiniteLaw Ω) (E : I → Ω → Prop) :
    eventMass P (fun ω => ∃ i, E i ω) ≤ ∑ i, eventMass P (E i) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : ∃ i, E i ω
  · rcases h with ⟨i,hi⟩
    simp only [show (∃ i, E i ω) from ⟨i,hi⟩, if_true]
    have hnon : ∀ j ∈ (Finset.univ : Finset I),
        0 ≤ if E j ω then P.weight ω else 0 := by
      intro j _; split_ifs <;> first | exact P.nonnegative ω | rfl
    have hle := Finset.single_le_sum hnon (Finset.mem_univ i)
    simpa [hi] using hle
  · simp only [h, if_false]
    apply Finset.sum_nonneg
    intro i _; split_ifs <;> first | exact P.nonnegative ω | rfl

theorem decoded_error_transfer (P : FiniteLaw Ω) (f g : Ω → ℝ)
    (bad : Ω → Prop) (hgood : ∀ ω, ¬bad ω → g ω = f ω) (μ ε : ℝ)
    (hε : 0 < ε) :
    eventMass P (fun ω => bad ω ∨ ε ≤ |g ω-μ|) ≤ eventMass P bad +
      expect P (fun ω => (f ω-μ)^2) / ε^2 := by
  have hsub : ∀ ω, (bad ω ∨ ε ≤ |g ω-μ|) → (bad ω ∨ ε ≤ |f ω-μ|) := by
    intro ω h
    by_cases hb : bad ω
    · exact Or.inl hb
    · exact Or.inr (by simpa [hb,hgood ω hb] using h)
  exact (event_mono P _ _ hsub).trans
    ((event_union P bad (fun ω => ε ≤ |f ω-μ|)).trans
      (add_le_add_left (finite_chebyshev P f μ ε hε) _))

theorem clip_error (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |max 0 (min 1 x)-t| ≤ |x-t| := by
  by_cases hx0 : x ≤ 0
  · rw [min_eq_right (hx0.trans (by norm_num)), max_eq_left hx0]
    rw [zero_sub, abs_neg, abs_of_nonneg ht0, abs_of_nonpos (by linarith)]
    linarith
  · by_cases hx1 : 1 ≤ x
    · rw [min_eq_left hx1, max_eq_right (by norm_num)]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right (le_of_not_ge hx1), max_eq_right (le_of_not_ge hx0)]

end DivergingKmers
