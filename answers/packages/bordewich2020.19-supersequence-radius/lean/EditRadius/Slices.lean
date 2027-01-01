module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

def sl (W : Word) (i j : ℕ) : Word := (W.take j).drop i

theorem sl_length {W : Word} {i j : ℕ} (hj : j ≤ W.length) :
    (sl W i j).length = j-i := by
  sorry

theorem sl_at {W : Word} {i j a : ℕ} (ha : i+a < j) :
    (sl W i j)[a]? = W[i+a]? := by
  sorry

theorem sl_eq {W U : Word} {i j u v : ℕ} (hj : j ≤ W.length) (hv : v ≤ U.length)
    (hl : j-i = v-u) (he : ∀ a < j-i, W[i+a]? = U[u+a]?) :
    sl W i j = sl U u v := by
  sorry

theorem sl_join {i j k : ℕ} (W : Word) (h : i ≤ j) (g : j ≤ k) :
    sl W i j ++ sl W j k = sl W i k := by
  sorry

theorem sl_inner {i j a b : ℕ} (W : Word) (hb : i+b ≤ j) :
    sl (sl W i j) a b = sl W (i+a) (i+b) := by
  sorry

theorem sl_mid {x y z : Word} {i j : ℕ} (hi : x.length ≤ i)
    (hj : j ≤ x.length+y.length) :
    sl (x ++ y ++ z) i j = sl y (i-x.length) (j-x.length) := by
  sorry

theorem sl_cut {X : Word} {i j : ℕ} (h : i ≤ j) :
    X.take i ++ sl X i j ++ X.drop j = X := by
  sorry

theorem path_zero {X T : Word} (h : Path 0 X T) : X = T := by
  sorry

end EditRadius
