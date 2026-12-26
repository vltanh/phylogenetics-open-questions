module
public import ParityTree.Event
@[expose] public noncomputable section
namespace ParityTree
open Finset

theorem product_loss {x y H r : ℝ} (px : 0 ≤ x) (py : 0 ≤ y)
    (h : 0 ≤ H) (a : H - x ≤ r) (b : H - y ≤ r) (c : 2*H-x-y ≤ r) :
    H*(H-r) ≤ x*y := by
  rcases le_total H x with k|k
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith : H-r ≤ y) h)
      (mul_le_mul_of_nonneg_right k py)
  rcases le_total H y with m|m
  · rw [mul_comm x]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith : H-r ≤ x) h)
      (mul_le_mul_of_nonneg_right m px)
  nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr m)]

theorem on_face {ρ : ℝ} (p : 0 ≤ ρ) (q : Table) (m : (∑ s, q s) = 1)
    (n : ∀ s, 0 ≤ q s) (a x y b : Cube) (h : Good (q a) (q x) (q y) (q b))
    (ha : oddAt a = true) (hx : oddAt x = false) (hy : oddAt y = false)
    (hb : oddAt b = true) (xy : x ≠ y) (ab : a ≠ b) :
    ρ ≤ error (noisy ρ) q ^ 2 + 2 * error (noisy ρ) q := by
  have t := (noise_total ρ).trans m.symm
  have X := one t x
  have Y := one t y
  have U := pair t x y xy
  have V := pair t.symm a b ab
  have sym : error q (noisy ρ) = error (noisy ρ) q :=
    sum_congr rfl fun _ _ => abs_sub_comm _ _
  rw [sym] at V
  have ax : noisy ρ x = high ρ := by simp [noisy,hx]
  have ay : noisy ρ y = high ρ := by simp [noisy,hy]
  have aa : noisy ρ a = low ρ := by simp [noisy,ha]
  have bb : noisy ρ b = low ρ := by simp [noisy,hb]
  rw [ax] at X U
  rw [ay] at Y U
  rw [aa,bb] at V
  let r := error (noisy ρ) q / 2
  have low_bound : high ρ * (high ρ - r) ≤ q x * q y :=
    product_loss (n x) (n y) (by unfold high; positivity)
      (by unfold r; linarith) (by unfold r; linarith) (by unfold r; linarith)
  have up : (q a + q b)^2 ≤ (2*low ρ + r)^2 :=
    pow_le_pow_left₀ (add_nonneg (n _) (n _)) (by unfold r; linarith) _
  have L : 4*(high ρ*(high ρ-r)) ≤ (2*low ρ+r)^2 := by
    unfold Good at h
    linarith [sq_nonneg (q a - q b)]
  unfold high low r at L
  linarith

theorem cube_bound (ρ : ℝ) (p : 0 ≤ ρ) (q : Table) (m : (∑ s, q s) = 1)
    (h : Three q) : ρ ≤ error (noisy ρ) q ^ 2 + 2 * error (noisy ρ) q := by
  have n (s : Cube) : 0 ≤ q s := by
    obtain ⟨u,v,w,e⟩ := h
    rw [e]
    exact add_nonneg (add_nonneg (pos u s) (pos v s)) (pos w s)
  obtain ⟨s,o,g⟩ := face_test q h
  rcases g with e|e|e
  · apply on_face p q m n _ _ _ _ e o
    all_goals revert o; rcases s with ⟨i,j,k⟩; cases i <;> cases j <;> cases k <;> decide
  · apply on_face p q m n _ _ _ _ e o
    all_goals revert o; rcases s with ⟨i,j,k⟩; cases i <;> cases j <;> cases k <;> decide
  · apply on_face p q m n _ _ _ _ e o
    all_goals revert o; rcases s with ⟨i,j,k⟩; cases i <;> cases j <;> cases k <;> decide

theorem projected_bound {α : Type} [Fintype α] (ρ : ℝ) (hρ : 0 ≤ ρ) (p q : α → ℝ)
    (m : (∑ s, q s) = 1) (f : α → Cube) (a : projection f p = noisy ρ)
    (b : Three (projection f q)) : ρ ≤ error p q ^ 2 + 2 * error p q := by
  have g := cube_bound ρ hρ _ ((projection_total q f).trans m) b
  rw [← a] at g
  have h := contraction p q f
  have n : 0 ≤ error (projection f p) (projection f q) :=
    sum_nonneg fun _ _ => abs_nonneg _
  exact le_trans g (add_le_add (pow_le_pow_left₀ n h _) (by linarith))

end ParityTree
