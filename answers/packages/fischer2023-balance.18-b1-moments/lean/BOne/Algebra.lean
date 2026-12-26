module
public import BOne.Defs
public noncomputable section
open scoped BigOperators Classical
open Filter
namespace BOne

theorem root_omission (a b : Tree) : proper (.fork a b) = full a + full b := by
  simp [proper, full]

theorem shift_singleton (v w x : ℚ) :
    move v (singleton w x) = singleton w (x+v) := by
  ext <;> simp [move, singleton] <;> ring

theorem independent_pair (v w x y : ℚ) :
    join (singleton v x) (singleton w y) = singleton (v*w) (x+y) := by
  ext <;> simp [join, singleton] <;> ring

private theorem tally_nil : tally [] = ⟨0,0,0⟩ := rfl
private theorem tally_cons (x : ℚ × ℚ) (xs : List (ℚ × ℚ)) :
    tally (x::xs) = plus (singleton x.1 x.2) (tally xs) := rfl

private theorem tally_append (xs ys : List (ℚ × ℚ)) :
    tally (xs++ys) = plus (tally xs) (tally ys) := by
  induction xs with
  | nil => simp [tally_nil, plus]
  | cons x xs ih =>
    rw [List.cons_append,tally_cons,tally_cons,ih]
    ext <;> simp [plus, add_assoc]

theorem translate_list (t : ℚ) (xs : List (ℚ × ℚ)) :
    tally (xs.map fun x => (x.1,x.2+t)) = move t (tally xs) := by
  induction xs with
  | nil => simp [tally_nil,move]
  | cons x xs ih =>
    simp only [List.map_cons,tally_cons,ih,← shift_singleton]
    ext <;> simp [plus,move] <;> ring

private theorem pair_fixed (x : ℚ × ℚ) (ys : List (ℚ × ℚ)) :
    tally (ys.map fun y => (x.1*y.1,x.2+y.2)) = join (singleton x.1 x.2) (tally ys) := by
  induction ys with
  | nil => simp [tally_nil,join]
  | cons y ys ih =>
    simp only [List.map_cons,tally_cons,ih,← independent_pair]
    ext <;> simp [join,plus] <;> ring

theorem product_lists (xs ys : List (ℚ × ℚ)) :
    tally (paired xs ys) = join (tally xs) (tally ys) := by
  induction xs with
  | nil => simp [paired,tally_nil,join]
  | cons x xs ih =>
    change tally ((ys.map (fun y => (x.1*y.1,x.2+y.2))) ++ paired xs ys) = _
    rw [tally_append,pair_fixed,ih,tally_cons]
    ext <;> simp [join,plus] <;> ring

theorem height_condition (a b : Tree) (h : ℕ) :
    height (.fork a b) ≤ h+1 ↔ height a ≤ h ∧ height b ≤ h := by
  simp [height, max_le_iff]

end BOne
