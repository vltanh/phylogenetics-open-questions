import YuleFitch.Main

namespace YuleFitchChallenge
open YuleFitch Finset
variable {α : Type*} [DecidableEq α]

theorem join_comm (U V : Finset α) : join U V = join V U := by
  exact YuleFitch.join_comm U V

theorem join_singleton_mem (s : α) (V : Finset α) : s ∈ join {s} V := by
  exact YuleFitch.join_singleton_mem s V

theorem join_singleton_eq (s : α) (V : Finset α) (hs : s ∈ V) :
    join {s} V = {s} := by
  exact YuleFitch.join_singleton_eq s V hs

theorem exclude_implies_two_bad (s : α) (U V : Finset α)
    (h : s ∉ join U V) : U ≠ {s} ∧ V ≠ {s} := by
  exact YuleFitch.exclude_implies_two_bad s U V h

theorem nonsingleton_implies_union (s : α) (U V : Finset α)
    (h : join U V ≠ {s}) :
    s ∉ U ∨ s ∉ V ∨ (U ≠ {s} ∧ V ≠ {s}) := by
  exact YuleFitch.nonsingleton_implies_union s U V h

theorem rectangular_parabola (b : ℝ) : b / 3 - b ^ 2 ≤ 1 / 36 := by
  exact YuleFitch.rectangular_parabola b

theorem barrier_equations (b : ℝ) :
    (b / 3 - b ^ 2) + b ^ 2 - b / 3 = 0 ∧
    (b / 3 - b ^ 2) + 2 * (b / 3) + b ^ 2 - b = 0 := by
  exact YuleFitch.barrier_equations b

theorem rectangular_certificate_optimal (rho a b : ℝ)
    (h₁ : rho + b ^ 2 ≤ a)
    (h₂ : rho + 2 * a + b ^ 2 ≤ b) : rho ≤ 1 / 36 := by
  exact YuleFitch.rectangular_certificate_optimal rho a b h₁ h₂

theorem boundBad_range (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1 / 36) :
    0 ≤ boundBad rho ∧ boundBad rho ≤ 1 / 6 := by
  exact YuleFitch.boundBad_range rho h0 h1

theorem boundBad_root (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1 / 36) :
    rho = boundBad rho / 3 - (boundBad rho) ^ 2 := by
  exact YuleFitch.boundBad_root rho h0 h1

end YuleFitchChallenge
