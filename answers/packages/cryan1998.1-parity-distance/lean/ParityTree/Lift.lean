module
public import ParityTree.Branch
@[expose] public noncomputable section
namespace ParityTree
open Finset
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem lift_three (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (X : ∀ a, 0 ≤ x a) (Y : ∀ b, 0 ≤ y b) (Z : ∀ c, 0 ≤ z c)
    (p : Table) (t : Three p) : branches (liftTable f g h x y z p) := by
  obtain ⟨a,b,c,e⟩ := t
  let k : Fin 3 → Factor := fun i => if i = 0 then a else if i = 1 then b else c
  refine ⟨fun i s => 2*x s*(k i).x (f s),fun i s => 2*y s*(k i).y (g s),
    fun i s => 2*z s*(k i).z (h s),?_,?_,?_,?_⟩
  · exact fun i s => mul_nonneg (mul_nonneg (by norm_num) (X s)) ((k i).hx _)
  · exact fun i s => mul_nonneg (mul_nonneg (by norm_num) (Y s)) ((k i).hy _)
  · exact fun i s => mul_nonneg (mul_nonneg (by norm_num) (Z s)) ((k i).hz _)
  intro s
  unfold liftTable
  rw [e]
  have h₀ : k 0 = a := rfl
  have h₁ : k 1 = b := rfl
  have h₂ : k 2 = c := rfl
  simp only [volume,term,block,h₀,h₁,h₂]
  ring

theorem lift_error (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (X : ∀ a, 0 ≤ x a) (Y : ∀ b, 0 ≤ y b) (Z : ∀ c, 0 ≤ z c)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2)
    (p q : Table) :
    error (liftTable f g h x y z p) (liftTable f g h x y z q) = error p q := by
  let d : Table := fun t => |p t - q t|
  have s := projection_total (liftTable f g h x y z d) (block f g h)
  rw [project_lift d f g h x y z u v w] at s
  apply Eq.trans _ s.symm
  unfold error
  apply sum_congr rfl
  intro a _
  have n : 0 ≤ volume x y z a := mul_nonneg (mul_nonneg (X _) (Y _)) (Z _)
  simp only [liftTable,d,← mul_sub,abs_mul,abs_of_nonneg n,abs_of_pos (by norm_num : (0:ℝ) < 8)]

theorem branch_attain (ρ : ℝ) (l : 0 ≤ ρ) (r : ρ ≤ 1)
    (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (X : ∀ a, 0 ≤ x a) (Y : ∀ b, 0 ≤ y b) (Z : ∀ c, 0 ≤ z c)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2) :
    ∃ q : A × B × C → ℝ, branches q ∧ (∑ a, q a) = 1 ∧
      error (target ρ f g h x y z) q = Real.sqrt (1+ρ) - 1 := by
  obtain ⟨p,t,m,e⟩ := (sharp ρ l r).1
  refine ⟨_,lift_three f g h x y z X Y Z p t,?_,?_⟩
  · have a := projection_total (liftTable f g h x y z p) (block f g h)
    rw [project_lift p f g h x y z u v w,m] at a
    exact a.symm
  exact (lift_error f g h x y z X Y Z u v w (noisy ρ) p).trans e

end ParityTree
