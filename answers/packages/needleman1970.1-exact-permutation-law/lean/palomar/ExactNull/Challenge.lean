import Mathlib
namespace ExactNull
def sumBy {A : Type*} (f : A → ℕ) : List A → ℕ
  | [] => 0
  | a :: xs => f a + sumBy f xs
def picks {A : Type*} : List A → List (A × List A)
  | [] => []
  | a :: xs => (a, xs) :: (picks xs).map (fun p => (p.1, a :: p.2))
def words {A C : Type*} (next : C → List (A × C)) : ℕ → C → List (List A)
  | 0, _ => [[]]
  | n + 1, c => (next c).flatMap (fun p =>
      (words next n p.2).map (fun w => p.1 :: w))
def count {A C S R : Type*} (next : C → List (A × C))
    (step : S → A → S) (finish : S → R) (event : R → Bool) :
    ℕ → C → S → ℕ
  | 0, _, s => if event (finish s) then 1 else 0
  | n + 1, c, s =>
      sumBy (fun p => count next step finish event n p.2 (step s p.1)) (next c)
def bothCount {A B S R : Type*} (step : List A → S → B → S)
    (init : List A → S) (finish : List A → S → R) (event : R → Bool)
    (xs : List A) (ys : List B) : ℕ :=
  sumBy (fun x => count picks (step x) (finish x) event ys.length ys (init x))
    (words picks xs.length xs)
end ExactNull

namespace ExactNullChallenge
open ExactNull
theorem count_exact {A C S R : Type*} (next : C → List (A × C))
    (step : S → A → S) (finish : S → R) (event : R → Bool)
    (n : ℕ) (c : C) (s : S) :
    count next step finish event n c s =
      sumBy (fun w => if event (finish (w.foldl step s)) then 1 else 0)
        (words next n c) := by
  sorry

theorem count_total {A S R : Type*} (step : S → A → S) (finish : S → R)
    (n : ℕ) (xs : List A) (s : S) (h : xs.length = n) :
    count picks step finish (fun _ => true) n xs s = n.factorial := by
  sorry

theorem both_exact {A B S R : Type*} (step : List A → S → B → S)
    (init : List A → S) (finish : List A → S → R) (event : R → Bool)
    (xs : List A) (ys : List B) :
    bothCount step init finish event xs ys =
      sumBy (fun x =>
        sumBy (fun y => if event (finish x (y.foldl (step x) (init x)))
          then 1 else 0) (words picks ys.length ys))
        (words picks xs.length xs) := by
  sorry

theorem both_total {A B S R : Type*} (step : List A → S → B → S)
    (init : List A → S) (finish : List A → S → R)
    (xs : List A) (ys : List B) :
    bothCount step init finish (fun _ => true) xs ys =
      xs.length.factorial * ys.length.factorial := by
  sorry

theorem oracle_exact {A B R : Type*} (score : List A → List B → R) (event : R → Bool)
    (xs : List A) (ys : List B) :
    bothCount (fun _ s b => s ++ [b]) (fun _ => []) score event xs ys =
      sumBy (fun x => sumBy (fun y => if event (score x y) then 1 else 0)
        (words picks ys.length ys)) (words picks xs.length xs) := by
  sorry

end ExactNullChallenge
