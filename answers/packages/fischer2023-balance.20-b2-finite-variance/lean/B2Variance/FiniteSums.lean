module

public import B2Variance.Defs

@[expose] public section

namespace B2Variance

@[simp] theorem total_nil {α : Type*} (f : α → ℚ) : total [] f = 0 := rfl
@[simp] theorem total_cons {α : Type*} (x : α) (xs : List α) (f : α → ℚ) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_congr {α : Type*} (xs : List α) {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

@[simp] theorem total_append {α : Type*} (xs ys : List α) (f : α → ℚ) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, add_assoc]

@[simp] theorem total_map {α β : Type*} (xs : List α) (g : α → β) (f : β → ℚ) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

@[simp] theorem total_flatMap {α β : Type*} (xs : List α) (g : α → List β)
    (f : β → ℚ) : total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, total_append, ih]
                    rfl

@[simp] theorem total_const {α : Type*} (xs : List α) (c : ℚ) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring

theorem total_add {α : Type*} (xs : List α) (f g : α → ℚ) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; ring

theorem total_sub {α : Type*} (xs : List α) (f g : α → ℚ) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; ring

theorem total_mul {α : Type*} (xs : List α) (c : ℚ) (f : α → ℚ) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; ring

theorem total_mul_right {α : Type*} (xs : List α) (f : α → ℚ) (c : ℚ) :
    total xs (fun x => f x * c) = total xs f * c := by
  simpa only [mul_comm] using total_mul xs c f

theorem total_div {α : Type*} (xs : List α) (f : α → ℚ) (c : ℚ) :
    total xs (fun x => f x / c) = total xs f / c := by
  simpa only [div_eq_mul_inv] using total_mul_right xs f c⁻¹

@[simp] theorem total_product {α β : Type*} (xs : List α) (ys : List β)
    (f : α × β → ℚ) :
    total (xs.product ys) f = total xs (fun x => total ys (fun y => f (x, y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.product, total]

theorem total_range (n : ℕ) (f : ℕ → ℚ) :
    total (List.range n) f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, total_append, ih, Finset.sum_range_succ]; simp [total]

theorem total_eq_sum_map {α : Type*} (xs : List α) (f : α → ℚ) :
    total xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

theorem total_finRange (n : ℕ) (f : Fin n → ℚ) :
    total (List.finRange n) f = ∑ i, f i := by
  rw [total_eq_sum_map, ← Fin.sum_univ_def]

end B2Variance
