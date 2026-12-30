module
public import CavenderQuartet.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical


set_option maxHeartbeats 2500000

def select : Fin 7 → Finset (Fin 4) :=
  ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},univ]

lemma product_sign (x : Pattern) (k : Fin 7) :
    signProducts x k = ∏ i : Fin 4, if i ∈ select k then sign (x i) else 1 := by
  fin_cases k <;> norm_num [signProducts,select,Fin.prod_univ_four]

lemma sign_bound (x : Bool) : sign x ∈ Set.Icc (-1:ℝ) 1 := by
  cases x <;> norm_num [sign]

lemma sign_parity (x : Pattern) (k : Fin 7) :
    signProducts x k ∈ Set.Icc (-1:ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le, product_sign, Finset.abs_prod]
  apply le_of_eq
  apply prod_eq_one
  intro i _
  rcases h : x i with _|_ <;> split <;> simp [sign]

lemma conditional {I : Type} [Fintype I] (w : I → ℝ) (b : I → Fin 4 → ℝ)
    (k : Fin 7) :
    moments (fun x => ∑ u, w u * ∏ i, ((1+b u i*sign (x i))/2)) k =
      ∑ u, w u * ∏ i : Fin 4, if i ∈ select k then b u i else 1 := by
  simp only [moments,Finset.sum_mul,product_sign]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u _
  simp only [mul_assoc,← Finset.mul_sum,← Finset.prod_mul_distrib]
  congr 1
  let f (i : Fin 4) (x : Bool) := (1+b u i*sign x)/2 *
    (if i ∈ select k then sign x else 1)
  change (∑ x : Pattern, ∏ i, f i (x i)) = _
  rw [← Fintype.prod_sum f]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ select k <;> simp [f,hi,sign] <;> ring

lemma sum_pattern (f : Pattern → ℝ) :
    ∑ x, f x = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f ![a,b,c,d] := by
  let e : (Bool × Bool × Bool × Bool) ≃ Pattern :=
    ⟨fun x => ![x.1,x.2.1,x.2.2.1,x.2.2.2],fun x => (x 0,x 1,x 2,x 3),
      by intro x; rfl, by intro x; funext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e f]
  simp only [Fintype.sum_prod_type]
  rfl

lemma sum_sign (f : Fin 4 → ℝ) :
    ∑ x : Pattern, ∏ i, ((1+f i*sign (x i))/2) = 1 := by
  let g (i : Fin 4) (x : Bool) := (1+f i*sign x)/2
  change (∑ x : Pattern, ∏ i, g i (x i)) = 1
  rw [← Fintype.prod_sum g]
  apply prod_eq_one
  intro i _
  simp [g,sign]
  ring

end CavenderQuartet
