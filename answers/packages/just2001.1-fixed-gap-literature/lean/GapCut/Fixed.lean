module
public import GapCut.Reduction
@[expose] public noncomputable section
namespace GapCut
open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E]

theorem incidence (u v : E → V)
    (degree : ∀ i, ∑ e, (eqv i (u e) + eqv i (v e)) = 3) : cubic u v := by
  intro f
  have t (i : V) : ∑ j, f j * eqv j i = f i := by simp [eqv]
  calc
    _ = ∑ e, ∑ j, f j * (eqv j (u e) + eqv j (v e)) := by
      simp only [mul_add,sum_add_distrib,t]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, degree, mul_comm _ (3 : ℝ)]
      rw [mul_sum]

theorem fixed [Nonempty V] (u v : E → V) (ne : ∀ e, u e ≠ v e)
    (hc : cubic u v) (q : ℕ) (scale : Fintype.card V = 3*q)
    (p : Slot V E (4*q) (12*q) → ℕ) (inj : Function.Injective p)
    (x y : V → Finset ℕ) (col : Finset ℕ → ℕ → ℕ)
    (R : Finset ℕ → Finset ℕ → List ℕ) (len : ℕ)
    (hx : ∀ i, (x i).card = len) (hy : ∀ i, (y i).card = len)
    (valid : ∀ a c : Finset ℕ, a.card = len → c.card = len → covers a c (R a c)) :
    ∃ z : V → Bool, gapPrice z (fun i => !z i) (fun _ => 2) (ends 1) +
      letters z (fun i => !z i) u v p (shift 1) =
        4*(Fintype.card V : ℝ)^2 + 4*q*uncut u v z ∧
      4*(Fintype.card V : ℝ)^2 + 4*q*uncut u v z ≤
        gapPrice x y (fun _ => 2) R + letters x y u v p col := by
  have c : (Fintype.card V : ℝ) = 3*q := by exact_mod_cast scale
  obtain ⟨a,_,bound⟩ := reduction u v ne hc p x y col (fun _ => 2) 1
    (by norm_num) (fun _ _ => le_rfl) (by push_cast; rw [c]; exact le_of_eq (by ring))
    (by push_cast; rw [c]; ring) R len hx hy valid
  refine ⟨side x a, ?_, ?_⟩
  · rw [upper u v ne p inj (fun _ => 2) 1 (by decide)]
    norm_num [bench]
  norm_num [bench] at bound
  exact bound

end GapCut
