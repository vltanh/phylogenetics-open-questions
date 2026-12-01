module
public import StarGuard.Main
public section

namespace StarGuardChallenge
open StarGuard

theorem attained {A} (s : Score A) (x y : List A) : Align s x y (dist s x y) := by
  exact StarGuard.attained s x y

theorem least {A} {s : Score A} {x y v} (h : Align s x y v) : dist s x y ≤ v := by
  exact StarGuard.least h

theorem symmetric {A} (s : Score A) (x y : List A) : dist s x y = dist s y x := by
  exact StarGuard.symmetric s x y

theorem triangle {A} (s : Score A) (x y z : List A) :
    dist s x z ≤ dist s x y + dist s y z := by
  exact StarGuard.triangle s x y z

theorem nonnegative {A} (s : Score A) (x y : List A) : 0 ≤ dist s x y := by
  exact StarGuard.nonnegative s x y

theorem padding_separation {A} (s : Score A) (a : A) (tail c : List A) (i h : Nat) :
    h * s.cost (some a) none ≤
      dist s c (guard a tail i) + dist s c (guard a tail (i+h)) := by
  exact StarGuard.padding_separation s a tail c i h

theorem guard_distance {A} (s : Score A) (a : A) (tail : List A) (i h : Nat)
    (self : s.cost (some a) (some a) = 0) (diag : intrinsic s tail = 0) :
    dist s (guard a tail i) (guard a tail (i+h)) = h * s.cost (some a) none := by
  exact StarGuard.guard_distance s a tail i h self diag

theorem guard_spread {A} (s : Score A) (a : A) (tail c : List A) (h : Nat)
    (others : List (List A)) :
    h * (h+1 : Nat) * s.cost (some a) none ≤ star s (guards a tail (2*h) ++ others) c := by
  exact StarGuard.guard_spread s a tail c h others

theorem guard_diagonal {A} (s : Score A) (a : A) (tail c : List A) (m : Nat)
    (others : List (List A)) :
    (m+1 : Nat) * intrinsic s tail ≤ 2 * star s (guards a tail m ++ others) c := by
  exact StarGuard.guard_diagonal s a tail c m others

theorem template_diagonal {A} (s : Score A) (marker wild : A) (k n : Nat) :
    intrinsic s (template marker wild k n) =
      n * (2*s.cost (some marker) (some marker) + (k+1 : Nat)*s.cost (some wild) (some wild)) := by
  exact StarGuard.template_diagonal s marker wild k n

theorem majority {A} (s : Score A) (g o : List (List A)) (t c : List A)
    (zero : ∀ x ∈ g, dist s t x = 0) :
    star s (g++o) t + ((g.length : ℝ) - o.length) * dist s c t ≤ star s (g++o) c := by
  exact StarGuard.majority s g o t c zero

theorem fresh_length {A} (a : A) (tail : List A) (leaves : List (List A)) (mem : tail ∈ leaves) :
    (fresh a tail leaves).length ≤ 2 * longest leaves + 1 := by
  exact StarGuard.fresh_length a tail leaves mem

theorem fresh_optimal {A} (s : Score A) (a : A) (tail : List A) (m : Nat) (o : List (List A))
    (free : s.cost (some a) none = 0) (diag : intrinsic s tail = 0) (count : o.length ≤ m+1) :
    let leaves := guards a tail m ++ o
    fresh a tail leaves ∉ leaves ∧ ∀ c, star s leaves (fresh a tail leaves) ≤ star s leaves c := by
  exact StarGuard.fresh_optimal s a tail m o free diag count

theorem matching_optimum (t : Nat) :
    (∀ color, matchingCut t color ≤ t) ∧ matchingCut t Prod.snd = t := by
  exact StarGuard.matching_optimum t

theorem guard_majority (k n : Nat) (hn : 0 < n) : n + 3*k + k*n < 5*n*(k+1)+1 := by
  exact StarGuard.guard_majority k n hn

theorem table_obstruction {A} (s : Score A) (a marker wild : A) (k : Nat) :
    (∀ α : ℝ, ∃ t : Nat, 0 < t ∧ ∀ (others : List (List A)) (c : List A),
      α*t < star s (wangLeaves a marker wild k (2*t) others) c) ∨
    (∀ n : Nat, 0 < n → ∀ others : List (List A), others.length ≤ n + 3*k + k*n →
      let T := template marker wild k n
      let X := wangLeaves a marker wild k n others
      fresh a T X ∉ X ∧ ∀ c, star s X (fresh a T X) ≤ star s X c) := by
  exact StarGuard.table_obstruction s a marker wild k

end StarGuardChallenge
