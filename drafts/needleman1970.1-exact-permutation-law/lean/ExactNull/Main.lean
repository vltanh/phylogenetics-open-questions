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

namespace ExactNull
theorem sumBy_append {A : Type*} (f : A → ℕ) (xs ys : List A) :
    sumBy f (xs ++ ys) = sumBy f xs + sumBy f ys := by
  induction xs with
  | nil => simp [sumBy]
  | cons a xs ih => simp [sumBy, ih, Nat.add_assoc]
theorem sumBy_map {A B : Type*} (f : B → ℕ) (g : A → B) (xs : List A) :
    sumBy f (xs.map g) = sumBy (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sumBy, ih]
theorem sumBy_flatMap {A B : Type*} (f : B → ℕ) (g : A → List B) (xs : List A) :
    sumBy f (xs.flatMap g) = sumBy (fun a => sumBy f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      change sumBy f (g a ++ xs.flatMap g) = _
      rw [sumBy_append, ih] <;> rfl
theorem sumBy_congr {A : Type*} {f g : A → ℕ} (xs : List A)
    (h : ∀ a, f a = g a) : sumBy f xs = sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sumBy, h a, ih]
theorem sumBy_const_on {A : Type*} (f : A → ℕ) (xs : List A) (k : ℕ)
    (h : ∀ a ∈ xs, f a = k) : sumBy f xs = xs.length * k := by
  induction xs with
  | nil => simp [sumBy]
  | cons a xs ih =>
      have ha := h a (by simp)
      have hb := ih (fun b hb => h b (by simp [hb]))
      simp [sumBy, ha, hb, Nat.add_mul, Nat.add_comm]
theorem sumBy_one {A : Type*} (xs : List A) :
    sumBy (fun _ => 1) xs = xs.length := by
  rw [sumBy_const_on (fun _ : A => 1) xs 1 (by simp), Nat.mul_one]
theorem picks_length {A : Type*} (xs : List A) :
    (picks xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [picks, ih]
theorem picks_rest_length {A : Type*} (xs : List A) (p : A × List A)
    (hp : p ∈ picks xs) : p.2.length + 1 = xs.length := by
  induction xs generalizing p with
  | nil => simp [picks] at hp
  | cons a xs ih =>
      change p ∈ (a, xs) :: (picks xs).map (fun q => (q.1, a :: q.2)) at hp
      rcases List.mem_cons.mp hp with h | h
      · subst p
        rfl
      · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
        rw [← heq]
        have hh := ih q hq
        simp only [List.length_cons]
        omega
theorem count_exact {A C S R : Type*} (next : C → List (A × C))
    (step : S → A → S) (finish : S → R) (event : R → Bool)
    (n : ℕ) (c : C) (s : S) :
    count next step finish event n c s =
      sumBy (fun w => if event (finish (w.foldl step s)) then 1 else 0)
        (words next n c) := by
  induction n generalizing c s with
  | zero => cases h : event (finish s) <;> simp [count, words, sumBy, h]
  | succ n ih =>
      simp only [count, words, sumBy_flatMap, sumBy_map, List.foldl_cons]
      apply sumBy_congr
      intro p
      exact ih p.2 (step s p.1)

theorem count_total {A S R : Type*} (step : S → A → S) (finish : S → R)
    (n : ℕ) (xs : List A) (s : S) (h : xs.length = n) :
    count picks step finish (fun _ => true) n xs s = n.factorial := by
  induction n generalizing xs s with
  | zero => simp [count]
  | succ n ih =>
      change sumBy (fun p => count picks step finish (fun _ => true) n p.2
        (step s p.1)) (picks xs) = (n + 1).factorial
      have hv : ∀ p ∈ picks xs, count picks step finish (fun _ => true) n p.2
          (step s p.1) = n.factorial := by
        intro p hp
        apply ih
        have hh := picks_rest_length xs p hp
        omega
      rw [sumBy_const_on _ _ _ hv, picks_length, h, Nat.factorial_succ]

theorem words_length {A : Type*} (xs : List A) :
    (words picks xs.length xs).length = xs.length.factorial := by
  have h := count_total (fun (_ : Unit) (_ : A) => ()) (fun _ => ())
    xs.length xs () rfl
  rw [count_exact] at h
  simpa [sumBy_one] using h
theorem fold_append {A : Type*} (w pre : List A) :
    w.foldl (fun s a => s ++ [a]) pre = pre ++ w := by
  induction w generalizing pre with
  | nil => simp
  | cons a w ih => simp [List.foldl_cons, ih, List.append_assoc]
theorem both_exact {A B S R : Type*} (step : List A → S → B → S)
    (init : List A → S) (finish : List A → S → R) (event : R → Bool)
    (xs : List A) (ys : List B) :
    bothCount step init finish event xs ys =
      sumBy (fun x =>
        sumBy (fun y => if event (finish x (y.foldl (step x) (init x)))
          then 1 else 0) (words picks ys.length ys))
        (words picks xs.length xs) := by
  unfold bothCount
  apply sumBy_congr
  intro x
  exact count_exact picks (step x) (finish x) event ys.length ys (init x)

theorem both_total {A B S R : Type*} (step : List A → S → B → S)
    (init : List A → S) (finish : List A → S → R)
    (xs : List A) (ys : List B) :
    bothCount step init finish (fun _ => true) xs ys =
      xs.length.factorial * ys.length.factorial := by
  unfold bothCount
  have hv : ∀ x ∈ words picks xs.length xs,
      count picks (step x) (finish x) (fun _ => true) ys.length ys (init x) =
        ys.length.factorial := by
    intro x _
    exact count_total (step x) (finish x) ys.length ys (init x) rfl
  rw [sumBy_const_on _ _ _ hv, words_length]

theorem oracle_exact {A B R : Type*} (score : List A → List B → R) (event : R → Bool)
    (xs : List A) (ys : List B) :
    bothCount (fun _ s b => s ++ [b]) (fun _ => []) score event xs ys =
      sumBy (fun x => sumBy (fun y => if event (score x y) then 1 else 0)
        (words picks ys.length ys)) (words picks xs.length xs) := by
  rw [both_exact]
  apply sumBy_congr
  intro x
  apply sumBy_congr
  intro y
  rw [fold_append, List.nil_append]

end ExactNull
