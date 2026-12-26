module
public import MixtureRisk.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {J : Type} [Fintype J]

theorem packing (K : J → J → ℝ) (p u v : J → ℝ)
    (left : ∀ j, ∑ i, u i*K i j = 1) (right : ∀ i, ∑ j, K i j*v j = p i)
    (nv : ∀ j, 0 ≤ v j) :
    mean u p = ∑ j, v j ∧
      ∀ f, (∀ j, ∑ i, f i*K i j ≤ 1) → mean f p ≤ mean u p := by
  have expand (f : J → ℝ) : mean f p = ∑ j, (∑ i, f i*K i j)*v j := by
    simp only [mean, ← right, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  have eq : mean u p = ∑ j, v j := by simp only [expand, left, one_mul]
  refine ⟨eq, fun f hf => ?_⟩
  rw [eq, expand]
  exact sum_le_sum fun j _ => mul_le_of_le_one_left (nv j) (hf j)

theorem tail_test (F : ℕ → ℕ → ℝ) (G : ℕ → ℝ) (a : ℝ)
    (inner : ∀ n, Filter.Tendsto (F n) Filter.atTop (nhds (G n)))
    (outer : Filter.Tendsto G Filter.atTop (nhds a))
    (mono : ∀ n, Monotone (F n)) (anti : Antitone G) :
    0 < a ↔ ∃ c : ℝ, 0 < c ∧ ∀ n, ∃ m, c < F n m := by
  constructor
  · intro ha
    refine ⟨a/2, half_pos ha, fun n => ?_⟩
    have h : a/2 < G n := (half_lt_self ha).trans_le (anti.le_of_tendsto outer n)
    exact ((inner n).eventually (lt_mem_nhds h)).exists
  · rintro ⟨c, hc, h⟩
    refine hc.trans_le (ge_of_tendsto' outer fun n => ?_)
    obtain ⟨m, hm⟩ := h n
    exact hm.le.trans ((mono n).ge_of_tendsto (inner n) m)

end MixtureRisk
