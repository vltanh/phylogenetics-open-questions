import Mathlib

/-!
Alphabet-free Fitch event implications and exact polynomial barriers.
This library formalizes the finite and algebraic lemmas. The classical finite-
state branching-process ODE and cooperative differential comparison are the
remaining paper-to-Lean bridges. No `sorry` or axioms appear in this file.
-/

namespace YuleFitch

open Finset

variable {α : Type*} [DecidableEq α]

def join (U V : Finset α) : Finset α :=
  if (U ∩ V).Nonempty then U ∩ V else U ∪ V

theorem join_comm (U V : Finset α) : join U V = join V U := by
  simp [join, inter_comm, union_comm]

/-- A true singleton child guarantees inclusion of its state at the parent. -/
theorem join_singleton_mem (s : α) (V : Finset α) : s ∈ join {s} V := by
  classical
  unfold join
  by_cases hv : s ∈ V
  · have hi : ({s} ∩ V : Finset α).Nonempty := ⟨s, by simp [hv]⟩
    simp [hi, hv]
  · have hi : ¬ ({s} ∩ V : Finset α).Nonempty := by
      intro h
      rcases h with ⟨x, hx⟩
      simp only [mem_inter, mem_singleton] at hx
      exact hv (hx.1 ▸ hx.2)
    simp [hi]

theorem join_singleton_eq (s : α) (V : Finset α) (hs : s ∈ V) :
    join {s} V = {s} := by
  classical
  have hi : ({s} ∩ V : Finset α).Nonempty := ⟨s, by simp [hs]⟩
  simp only [join, if_pos hi]
  ext x
  simp only [mem_inter, mem_singleton]
  constructor
  · exact And.left
  · intro hx
    exact ⟨hx, hx ▸ hs⟩

/-- If the join excludes s, neither child can be the true singleton. -/
theorem exclude_implies_two_bad (s : α) (U V : Finset α)
    (h : s ∉ join U V) : U ≠ {s} ∧ V ≠ {s} := by
  constructor
  · intro hu
    have hs := join_singleton_mem s V
    exact h (hu ▸ hs)
  · intro hv
    have hs := join_singleton_mem s U
    rw [join_comm] at hs
    exact h (hv ▸ hs)

/-- If the join is not the true singleton, either a child excludes s or both
children are themselves not the true singleton. -/
theorem nonsingleton_implies_union (s : α) (U V : Finset α)
    (h : join U V ≠ {s}) :
    s ∉ U ∨ s ∉ V ∨ (U ≠ {s} ∧ V ≠ {s}) := by
  by_cases hu : s ∈ U
  · by_cases hv : s ∈ V
    · right; right
      constructor
      · intro he
        exact h (he ▸ join_singleton_eq s V hv)
      · intro he
        have he' : join U V = {s} := by
          rw [he, join_comm]
          exact join_singleton_eq s U hu
        exact h he'
    · exact Or.inr (Or.inl hv)
  · exact Or.inl hu

/-! The polynomial supersolution is exact and independent of state count. -/

theorem rectangular_parabola (b : ℝ) : b / 3 - b ^ 2 ≤ 1 / 36 := by
  nlinarith [sq_nonneg (b - 1 / 6)]

theorem barrier_equations (b : ℝ) :
    (b / 3 - b ^ 2) + b ^ 2 - b / 3 = 0 ∧
    (b / 3 - b ^ 2) + 2 * (b / 3) + b ^ 2 - b = 0 := by
  constructor <;> ring

/-- No constant rectangle of these two-event polynomial differential bounds
can work above rho = 1/36. This is NOT a statement about the true threshold. -/
theorem rectangular_certificate_optimal (rho a b : ℝ)
    (h₁ : rho + b ^ 2 ≤ a)
    (h₂ : rho + 2 * a + b ^ 2 ≤ b) : rho ≤ 1 / 36 := by
  have hb : 3 * rho + 3 * b ^ 2 ≤ b := by linarith
  have hρ : rho ≤ b / 3 - b ^ 2 := by linarith
  exact hρ.trans (rectangular_parabola b)

noncomputable def boundBad (rho : ℝ) : ℝ := (1 - Real.sqrt (1 - 36 * rho)) / 6

theorem boundBad_range (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1 / 36) :
    0 ≤ boundBad rho ∧ boundBad rho ≤ 1 / 6 := by
  have hd : 0 ≤ 1 - 36 * rho := by linarith
  have hs := Real.sq_sqrt hd
  have hp := Real.sqrt_nonneg (1 - 36 * rho)
  unfold boundBad
  constructor <;> nlinarith [hs]

theorem boundBad_root (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1 / 36) :
    rho = boundBad rho / 3 - (boundBad rho) ^ 2 := by
  have hd : 0 ≤ 1 - 36 * rho := by linarith
  have hs := Real.sq_sqrt hd
  unfold boundBad
  nlinarith [hs]

end YuleFitch
