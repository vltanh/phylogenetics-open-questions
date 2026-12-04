module
public import SecondaryCut.Defs
public section
noncomputable section
namespace SecondaryCut
open Letter

private theorem edit_diagonal_le (d : Option α → Option α → Nat)
    (x y : α) (xs ys : List α) :
    edit d (x::xs) (y::ys) ≤ d (some x) (some y) + edit d xs ys := by
  rw [edit]
  exact min_le_left _ _

private theorem edit_delete_le (d : Option α → Option α → Nat) (x : α) (xs ys : List α) :
    edit d (x::xs) ys ≤ d (some x) none + edit d xs ys := by
  cases ys with
  | nil => rw [edit]
  | cons y ys => rw [edit]; exact (min_le_right _ _).trans (min_le_left _ _)

private theorem edit_insert_le (d : Option α → Option α → Nat) (y : α) (xs ys : List α) :
    edit d xs (y::ys) ≤ d none (some y) + edit d xs ys := by
  cases xs with
  | nil => simp [edit]
  | cons x xs => rw [edit]; exact (min_le_right _ _).trans (min_le_right _ _)

private theorem edit_append_le (d : Option α → Option α → Nat) (a b c e : List α) :
    edit d (a++b) (c++e) ≤ edit d a c + edit d b e := by
  induction a,c using edit.induct with
  | case1 ys =>
    induction ys with
    | nil => simp [edit]
    | cons y ys ih =>
      simp only [List.nil_append,List.cons_append]
      apply (edit_insert_le d y b (ys++e)).trans
      simp only [edit.eq_1, List.map_cons,List.sum_cons]
      simp only [List.nil_append, edit.eq_1] at ih
      omega
  | case2 x xs ih =>
    simp only [List.cons_append,List.nil_append]
    apply (edit_delete_le d x (xs++b) e).trans
    simp only [edit.eq_2]
    simp only [List.nil_append] at ih
    omega
  | case3 x xs y ys hd hi hj =>
    simp only [List.cons_append, edit.eq_3]
    rw [← min_add_add_right, ← min_add_add_right]
    simp only [List.cons_append] at hi hj
    exact min_le_min (by omega) (min_le_min (by omega) (by omega))

theorem forced_excess (d : Option α → Option α → Nat) (x y : List α) (i j : Nat) :
    secondary d x y i j + edit d x y =
    edit d (x.take i) (y.take j) + edit d (x.drop i) (y.drop j) := by
  unfold secondary
  apply Nat.sub_add_cancel
  have h := edit_append_le d (x.take i) (x.drop i) (y.take j) (y.drop j)
  simpa only [List.take_append_drop] using h

theorem genuine_metric [DecidableEq ι] (near : ι → ι → Bool)
    (sym : ∀ u v, near u v = near v u) : IsMetricCost (metric near) := by
  have bounds (a b : Option (Letter ι)) (hne : a ≠ b) :
      1 ≤ metric near a b ∧ metric near a b ≤ 2 := by
    simp only [metric,ite_eq_right hne]
    split
    · split <;> omega
    · omega
  have distance_zero (a b : Option (Letter ι)) :
      metric near a b = 0 ↔ a = b := by
    constructor
    · intro hz
      by_contra hne
      have hb := (bounds a b hne).1
      omega
    · rintro rfl
      simp [metric]
  refine ⟨distance_zero,?_,?_⟩
  · intro a b
    by_cases he : a=b
    · simp [he]
    · simp only [metric,ite_eq_right he,ite_eq_right (Ne.symm he)]
      cases a with
      | none => cases b with
        | none => rfl
        | some b => cases b <;> rfl
      | some a =>
        cases b with
        | none => cases a <;> rfl
        | some b =>
          cases a <;> cases b
          all_goals try rfl
          rename_i u b v c
          change (if b ≠ c ∧ near u v = true then (1:ℕ) else 2) =
            if c ≠ b ∧ near v u = true then 1 else 2
          have eq : (b ≠ c ∧ near u v = true) ↔ (c ≠ b ∧ near v u = true) :=
            and_congr ne_comm (by rw [sym u v])
          by_cases h : b ≠ c ∧ near u v = true
          · rw [ite_eq_left h,ite_eq_left (eq.mp h)]
          · rw [ite_eq_right h,ite_eq_right (eq.not.mp h)]
  · intro a b c
    by_cases h₁ : a=b
    · simp [h₁,metric]
    · by_cases h₂ : b=c
      · simp [h₂,metric]
      · by_cases h₃ : a=c
        · simp [h₃,metric]
        · have x := (bounds a b h₁).1
          have y := (bounds b c h₂).1
          have z := (bounds a c h₃).2
          omega

theorem anchor_values [DecidableEq ι] (near : ι → ι → Bool) (u : ι) (j : CutPos) :
    secondary (metric near) (anchor ι) (regular u) 2 j.val = guard j := by
  fin_cases j <;> simp [anchor,regular,metric,secondary,edit,guard,List.replicate_succ]

theorem edge_values [DecidableEq ι] (near : ι → ι → Bool) (u v : ι)
    (huv : u≠v) (hnear : near u v = true) (i j : CutPos) :
    secondary (metric near) (regular u) (regular v) i.val j.val = edgeTable i j := by
  fin_cases i <;> fin_cases j <;> simp [regular,metric,secondary,edit,edgeTable,huv,hnear]

theorem nonedge_zero [DecidableEq ι] (near : ι → ι → Bool) (u v : ι)
    (huv : u≠v) (hnear : near u v = false) (i j : CutPos) :
    secondary (metric near) (regular u) (regular v) i.val j.val = 0 := by
  fin_cases i <;> fin_cases j <;> simp [regular,metric,secondary,edit,huv,hnear]

end SecondaryCut
