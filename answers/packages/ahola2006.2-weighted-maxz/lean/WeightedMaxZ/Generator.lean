module

public import WeightedMaxZ.Spectral

@[expose] public section

namespace WeightedMaxZ

open scoped BigOperators
noncomputable section

variable {K A : Type*} [Fintype K] [Fintype A] [DecidableEq A] [DecidableEq K]

theorem constant_generator (B : SpectralBasis A K) (ρ : ℝ) (a b : A) :
    spectralGenerator B (fun _ => ρ) a b = equalInputGenerator B ρ a b := by
  have hs : (∑ k, ρ * B.phi k a * B.phi k b) = ρ * ∑ k, B.phi k a * B.phi k b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold spectralGenerator equalInputGenerator
  rw [hs]
  apply (mul_left_cancel₀ (ne_of_gt (B.pi_pos a)))
  calc
    _ = -ρ * (B.pi a * B.pi b * ∑ k, B.phi k a * B.phi k b) := by ring
    _ = -ρ * ((if a = b then B.pi a else 0) - B.pi a * B.pi b) := by
      rw [B.complete]
    _ = _ := by split_ifs <;> ring

theorem spectral_generator_mode (B : SpectralBasis A K) (rate : K → ℝ) (k : K) (a : A) :
    (∑ b, spectralGenerator B rate a b * B.phi k b) = -rate k * B.phi k a := by
  classical
  unfold spectralGenerator
  calc
    _ = ∑ b, ∑ l, (-rate l * B.phi l a) *
        (B.pi b * B.phi l b * B.phi k b) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ l, ∑ b, (-rate l * B.phi l a) *
        (B.pi b * B.phi l b * B.phi k b) := Finset.sum_comm
    _ = ∑ l, (-rate l * B.phi l a) *
        (∑ b, B.pi b * B.phi l b * B.phi k b) := by simp_rw [Finset.mul_sum]
    _ = _ := by simp [B.orthonormal]

theorem equal_input_generator_mode (B : SpectralBasis A K) (ρ : ℝ) (k : K) (a : A) :
    (∑ b, equalInputGenerator B ρ a b * B.phi k b) = -ρ * B.phi k a := by
  simp_rw [← constant_generator B ρ]
  exact spectral_generator_mode B (fun _ => ρ) k a

/-- Paper Corollary 4.1: a single nonzero spectral rate is exactly the
equal-input/F81 generator class, by explicit matrix reconstruction. -/
theorem generator_equal_input_iff (B : SpectralBasis A K) (rate : K → ℝ) (ρ : ℝ) :
    (∀ a b, spectralGenerator B rate a b = equalInputGenerator B ρ a b) ↔
      ∀ k, rate k = ρ := by
  classical
  constructor
  · intro h k
    have hex : ∃ a, B.phi k a ≠ 0 := by
      by_contra hn
      push_neg at hn
      have ho := B.orthonormal k k
      simp [hn] at ho
    obtain ⟨a, ha⟩ := hex
    have he : -rate k * B.phi k a = -ρ * B.phi k a := by
      calc
        _ = ∑ b, spectralGenerator B rate a b * B.phi k b :=
          (spectral_generator_mode B rate k a).symm
        _ = ∑ b, equalInputGenerator B ρ a b * B.phi k b := by simp_rw [h]
        _ = _ := equal_input_generator_mode B ρ k a
    apply (mul_right_cancel₀ ha)
    linarith
  · intro h a b
    have hr : rate = fun _ => ρ := funext h
    rw [hr]
    exact constant_generator B ρ a b

end
end WeightedMaxZ
