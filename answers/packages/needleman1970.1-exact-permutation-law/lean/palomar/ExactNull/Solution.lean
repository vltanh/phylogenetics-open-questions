import ExactNull.Main
namespace ExactNullChallenge
open ExactNull
theorem count_exact {A C S R : Type*} (next : C → List (A × C))
    (step : S → A → S) (finish : S → R) (event : R → Bool)
    (n : ℕ) (c : C) (s : S) :
    count next step finish event n c s =
      sumBy (fun w => if event (finish (w.foldl step s)) then 1 else 0)
        (words next n c) := by
  exact ExactNull.count_exact next step finish event n c s

theorem count_total {A S R : Type*} (step : S → A → S) (finish : S → R)
    (n : ℕ) (xs : List A) (s : S) (h : xs.length = n) :
    count picks step finish (fun _ => true) n xs s = n.factorial := by
  exact ExactNull.count_total step finish n xs s h

theorem both_exact {A B S R : Type*} (step : List A → S → B → S)
    (init : List A → S) (finish : List A → S → R) (event : R → Bool)
    (xs : List A) (ys : List B) :
    bothCount step init finish event xs ys =
      sumBy (fun x =>
        sumBy (fun y => if event (finish x (y.foldl (step x) (init x)))
          then 1 else 0) (words picks ys.length ys))
        (words picks xs.length xs) := by
  exact ExactNull.both_exact step init finish event xs ys

theorem both_total {A B S R : Type*} (step : List A → S → B → S)
    (init : List A → S) (finish : List A → S → R)
    (xs : List A) (ys : List B) :
    bothCount step init finish (fun _ => true) xs ys =
      xs.length.factorial * ys.length.factorial := by
  exact ExactNull.both_total step init finish xs ys

theorem oracle_exact {A B R : Type*} (score : List A → List B → R) (event : R → Bool)
    (xs : List A) (ys : List B) :
    bothCount (fun _ s b => s ++ [b]) (fun _ => []) score event xs ys =
      sumBy (fun x => sumBy (fun y => if event (score x y) then 1 else 0)
        (words picks ys.length ys)) (words picks xs.length xs) := by
  exact ExactNull.oracle_exact score event xs ys

end ExactNullChallenge
