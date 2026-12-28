module

public import SplitTest.Law

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype A] in
theorem replace_product (i : I) (p : I → A → ℝ) (x : I → A) (y : A) :
    (∏ j, p j (Function.update x i y j)) * p i (x i) = (∏ j, p j (x j)) * p i y := by
  have h : (∏ j ∈ univ.erase i, p j (Function.update x i y j)) =
      ∏ j ∈ univ.erase i, p j (x j) := by
    refine prod_congr rfl ?_
    intro j l
    rw [Function.update_of_ne (mem_erase.mp l).1]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _
    (fun j => p j (x j)) (mem_univ i),Function.update_self,h]
  ring

theorem resample (i : I) {p : I → A → ℝ} (h : Law (p i)) (f : (I → A) → ℝ) :
    avg (fun x => ∏ j, p j (x j)) f =
    avg (fun x => ∏ j, p j (x j)) (fun x => avg (p i) (fun y => f (Function.update x i y))) := by
  let swap (t : (I → A) × A) := (Function.update t.1 i t.2, t.1 i)
  have inv : Function.Involutive swap := by rintro ⟨x,y⟩; simp [swap]
  let e := Equiv.mk swap swap inv inv
  have eq := Fintype.sum_equiv e
    (fun t => (∏ j, p j (t.1 j)) * (p i t.2 * f (Function.update t.1 i t.2)))
    (fun t => (∏ j, p j (t.1 j)) * (p i t.2 * f t.1))
    (by
      rintro ⟨x,y⟩
      change _ = (∏ j, p j (Function.update x i y j)) * (p i (x i) * f (Function.update x i y))
      rw [← mul_assoc,← mul_assoc,replace_product])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp only [← mul_sum,← sum_mul,h.2,one_mul] at eq
  exact eq.symm

variable {p : I → A → ℝ}

theorem avg_coord (h : ∀ i, Law (p i)) (i : I) (f : A → ℝ) :
    avg (fun x : I → A => ∏ j, p j (x j)) (fun x => f (x i)) = avg (p i) f := by
  rw [resample i (h i)]
  simp only [Function.update_self]
  exact (Law.product h).const _

theorem avg_coords (h : ∀ i, Law (p i)) {i j : I} (ne : j ≠ i) (f g : A → ℝ) :
    avg (fun x : I → A => ∏ l, p l (x l)) (fun x => f (x i) * g (x j)) =
      avg (p i) f * avg (p j) g := by
  rw [resample j (h j)]
  simp only [Function.update_of_ne ne.symm,Function.update_self,avg_mul]
  rw [mul_comm]
  simp_rw [mul_comm _ (avg (p j) g)]
  rw [avg_mul,avg_coord h]

end SplitTest
