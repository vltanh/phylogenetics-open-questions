module
public import LibraryTrace.Weighted
public import LibraryTrace.Average
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

theorem support_bound {k B : ℕ} {width : Layout k}
    (lib : Fin B → Backbone width) (D : Fin B → ℕ)
    (hd : ∀ b i j x y, i < j → 0 < contribution (lib b) i j x y →
      (lib b).count i * (lib b).count j ≤ D b) :
    ∃ t : Trace width, mass (fun i j x y => libraryWeights lib i j x y ^ 2) ≤
      (∑ b, D b) * score (libraryWeights lib) t := by
  obtain ⟨t,ht⟩ := library_certificate lib
  refine ⟨t,?_⟩
  apply (Nat.cast_le (α := ℚ)).mp
  refine (weighted_certificate lib D hd).trans ?_
  rw [Nat.cast_mul,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ht b) (by positivity)

theorem bounded_representatives {k B r : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) (hB : 0 < B) (hr : 0 < r)
    (hcount : ∀ b i, (library b).count i ≤ r) :
    ∃ trace : Trace width, ∀ other : Trace width,
      (score (libraryWeights library) other : ℚ) / ((B : ℚ) * (r : ℚ) ^ 2) ≤
        (score (libraryWeights library) trace : ℚ) := by
  obtain ⟨t,ht⟩ := support_bound library (fun _ => r ^ 2)
    (fun b i j _ _ _ _ => (Nat.mul_le_mul (hcount b i) (hcount b j)).trans_eq (sq r).symm)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at ht
  refine ⟨t,fun other => (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast (score_le_squares _ other).trans ht

end LibraryTrace
