module
public import ParityTree.Sharp
public import ParityTree.Risk
@[expose] public noncomputable section
namespace ParityTree
open Finset
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem split_sum (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ) (s : Cube) :
    projection (block f g h) (volume x y z) s =
      fibre f x s.1 * fibre g y s.2.1 * fibre h z s.2.2 := by
  rcases s with ⟨i,j,k⟩
  simp only [projection,Fintype.sum_prod_type,block,Prod.mk.injEq,volume,fibre]
  rw [mul_assoc]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases u : f a = i <;> by_cases v : g b = j <;> by_cases w : h c = k <;> simp [u,v,w,mul_assoc]

theorem project_three (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (q : A × B × C → ℝ) (m : branches q) : Three (projection (block f g h) q) := by
  obtain ⟨x,y,z,u,v,w,e⟩ := m
  have nn {α : Type} [Fintype α] {t : α → Bool} {b : α → ℝ} (hb : ∀ a, 0 ≤ b a)
      (i : Bool) : 0 ≤ fibre t b i := by
    apply sum_nonneg
    intro a _
    split
    · exact hb _
    exact le_rfl
  let d (i : Fin 3) : Factor :=
    ⟨fibre f (x i),fibre g (y i),fibre h (z i),nn (u i),nn (v i),nn (w i)⟩
  refine ⟨d 0,d 1,d 2,?_⟩
  intro s
  have add (P Q : A × B × C → ℝ) :
      projection (block f g h) (fun t => P t + Q t) s =
        projection (block f g h) P s + projection (block f g h) Q s := by
    unfold projection
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro a _
    split <;> simp
  rw [funext e,add,add,split_sum,split_sum,split_sum]
  rfl

theorem project_lift (p : Table) (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2) :
    projection (block f g h) (liftTable f g h x y z p) = p := by
  funext s
  calc
    _ = projection (block f g h) (volume x y z) s * (8 * p s) := by
      unfold projection
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      split
      · rename_i eq
        simp [liftTable,eq]
      simp
    _ = _ := by rw [split_sum,u,v,w]; ring

theorem project_target (ρ : ℝ) (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2) :
    projection (block f g h) (target ρ f g h x y z) = noisy ρ :=
  project_lift _ f g h x y z u v w

theorem branch_bound (ρ : ℝ) (l : 0 ≤ ρ) (f : A → Bool) (g : B → Bool) (h : C → Bool)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ)
    (u : ∀ i, fibre f x i = 1/2) (v : ∀ i, fibre g y i = 1/2) (w : ∀ i, fibre h z i = 1/2)
    (q : A × B × C → ℝ) (m : (∑ a, q a) = 1) (t : branches q) :
    Real.sqrt (1+ρ) - 1 ≤ error (target ρ f g h x y z) q := by
  have b := projected_bound ρ l _ q m _ (project_target ρ f g h x y z u v w)
    (project_three f g h q t)
  have n : 0 ≤ error (target ρ f g h x y z) q := sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_le_iff_le_add,Real.sqrt_le_left (by linarith)]
  linarith

end ParityTree
