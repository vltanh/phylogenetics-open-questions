module
public import RMNetwork.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

theorem transition_total {r : ℕ} (p : ℝ) (a : Choice r) :
    ∑ b : Choice r, transition p a b = 1 := by
  unfold transition
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Bool)
    (fun i b => if a i = b then 1-p else p)]
  refine prod_eq_one fun i _ => ?_
  cases a i <;> simp

theorem transition_symm {r : ℕ} (p : ℝ) (a b : Choice r) :
    transition p a b = transition p b a := by
  unfold transition
  exact prod_congr rfl fun i _ => by simp [eq_comm]

theorem transition_comp {r : ℕ} (p u : ℝ) (a b : Choice r) :
    ∑ c : Choice r, transition p a c * transition u c b =
    transition (p + u - 2*p*u) a b := by
  unfold transition
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r => Bool)
    (fun i c => (if a i = c then 1-p else p) * (if c = b i then 1-u else u))]
  refine prod_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> simp <;> ring

theorem word_mean {n r q : ℕ} (N : Network n r) (μ p : ℝ) (w : List (Pattern n q)) :
    wordLaw N μ p w = (∑ a : Choice r, suffixLaw N μ p w a) / (2^r : ℝ) := by
  cases w with
  | nil =>
    simp [wordLaw, suffixLaw, Choice]
  | cons x w =>
    simp only [wordLaw, suffixLaw]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul, ← sum_mul]
    simp_rw [transition_symm p _ b, transition_total, one_mul]

end RMNetwork
