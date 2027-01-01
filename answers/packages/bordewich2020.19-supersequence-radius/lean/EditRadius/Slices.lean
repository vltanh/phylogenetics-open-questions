module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

def sl (W : Word) (i j : ℕ) : Word := (W.take j).drop i

theorem sl_length {W : Word} {i j : ℕ} (hj : j ≤ W.length) :
    (sl W i j).length = j-i := by
  rw [sl, List.length_drop, List.length_take_of_le hj]

theorem sl_at {W : Word} {i j a : ℕ} (ha : i+a < j) :
    (sl W i j)[a]? = W[i+a]? := by
  rw [sl, List.getElem?_drop, List.getElem?_take_of_lt ha]

theorem sl_eq {W U : Word} {i j u v : ℕ} (hj : j ≤ W.length) (hv : v ≤ U.length)
    (hl : j-i = v-u) (he : ∀ a < j-i, W[i+a]? = U[u+a]?) :
    sl W i j = sl U u v := by
  apply List.ext_getElem?
  intro a
  by_cases ha : a < j-i
  · rw [sl_at (by omega), sl_at (by omega), he a ha]
  rw [List.getElem?_eq_none (by rw [sl_length hj]; omega),
    List.getElem?_eq_none (by rw [sl_length hv]; omega)]

theorem sl_join {i j k : ℕ} (W : Word) (h : i ≤ j) (g : j ≤ k) :
    sl W i j ++ sl W j k = sl W i k := by
  simpa only [sl, List.take_drop, List.drop_drop, Nat.add_sub_of_le h,
    List.take_take, min_eq_left g] using List.take_append_drop (j-i) ((W.take k).drop i)

theorem sl_inner {i j a b : ℕ} (W : Word) (hb : i+b ≤ j) :
    sl (sl W i j) a b = sl W (i+a) (i+b) := by
  simp only [sl, List.take_drop, List.take_take, min_eq_left hb, List.drop_drop]

theorem sl_mid {x y z : Word} {i j : ℕ} (hi : x.length ≤ i)
    (hj : j ≤ x.length+y.length) :
    sl (x ++ y ++ z) i j = sl y (i-x.length) (j-x.length) := by
  have bound : j ≤ (x ++ y).length := by simpa using hj
  unfold sl
  rw [List.take_append_of_le_length bound, List.drop_take, List.drop_append,
    List.drop_eq_nil_of_le hi, List.nil_append, List.drop_take,
    show j-x.length-(i-x.length) = j-i by omega]

theorem sl_cut {X : Word} {i j : ℕ} (h : i ≤ j) :
    X.take i ++ sl X i j ++ X.drop j = X := by
  have eq := List.take_append_drop i (X.take j)
  rw [List.take_take, min_eq_left h] at eq
  rw [sl, eq, List.take_append_drop]

theorem path_zero {X T : Word} (h : Path 0 X T) : X = T := by
  generalize hz : 0 = n at h
  induction h with
  | nil => rfl
  | drop | add => omega
  | pair p _ ih => rw [p.resolve_right (by omega), ih (by omega)]

end EditRadius
