module

public import SplitRecall.Laws

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


theorem spine_zero (f : (Fin 1 → A) → ℝ) :
    avg (spineLaw pi P 0) f = avg pi (fun a => f (fun _ => a)) := by
  let e : A ≃ (Fin 1 → A) := ⟨fun a _ => a,fun x => x 0,fun _ => rfl,
    fun x => by ext i; fin_cases i; rfl⟩
  exact (Fintype.sum_equiv e _ _ fun a => by simp [e,spineLaw]).symm

def appendOne {n : ℕ} (c : Fin n → A) (a : A) : Fin (n+1) → A :=
  Fin.snoc (α := fun _ => A) c a

omit [Fintype A] in
@[simp] theorem append_before {n : ℕ} (c : Fin n → A) (a : A) (i : Fin n) :
    appendOne c a i.castSucc = c i :=
  Fin.snoc_castSucc _ _ _

omit [Fintype A] in
@[simp] theorem append_last {n : ℕ} (c : Fin n → A) (a : A) :
    appendOne c a (Fin.last n) = a := Fin.snoc_last _ _

omit [Fintype A] in
@[simp] theorem append_start {n : ℕ} (c : Fin (n+1) → A) (a : A) :
    appendOne c a 0 = c 0 := by simpa using append_before c a 0

omit [Fintype A] in
theorem spine_append (n : ℕ) (c : Fin (n+1) → A) (a : A) :
    spineLaw pi P (n+1) (appendOne c a) =
      spineLaw pi P n c * P (c (Fin.last n)) a := by
  unfold spineLaw
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc,Fin.succ_last,append_before,append_last,append_start,mul_assoc]

theorem spine_sum (n : ℕ) (f : (Fin (n+2) → A) → ℝ) :
    avg (spineLaw pi P (n+1)) f =
    avg (spineLaw pi P n) (fun c => avg (P (c (Fin.last n))) (fun a => f (appendOne c a))) := by
  let e := Fin.snocEquiv (fun _ : Fin (n+2) => A)
  unfold avg
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type_right]
  simp only [mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
  change spineLaw pi P (n+1) (appendOne c a) * _ = _
  rw [spine_append,mul_assoc]
  rfl

theorem spine_valid (hP : stationary pi P) (n : ℕ) : validLaw (spineLaw pi P n) := by
  refine ⟨fun c => mul_nonneg (hP.2.1.1 _) (prod_nonneg fun _ _ => (hP.1 _).1 _),?_⟩
  suffices h : avg (spineLaw pi P n) (fun _ => 1) = 1 by simpa [avg] using h
  induction n with
  | zero => rw [spine_zero,avg_const hP.2.1]
  | succ n ih =>
    rw [spine_sum]
    simpa only [fun a => avg_const (hP.1 a) 1] using ih

theorem spine_marginal (hP : stationary pi P) (n : ℕ) (i : Fin (n+1)) (f : A → ℝ) :
    avg (spineLaw pi P n) (fun c => f (c i)) = avg pi f := by
  induction n generalizing f with
  | zero => rw [spine_zero]
  | succ n ih =>
    rw [spine_sum]
    cases i using Fin.lastCases with
    | cast i =>
      simp only [append_before,fun a z => avg_const (hP.1 a) z]
      exact ih i f
    | last =>
      simp only [append_last]
      rw [ih (Fin.last n) (fun a => avg (P a) f)]
      simp only [avg,mul_sum,← mul_assoc]
      rw [sum_comm]
      simp only [← sum_mul,hP.2.2.2]

end SplitRecall
