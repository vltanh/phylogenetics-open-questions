import Std

/-! Integer-weighted Bernoulli histories for a triple observed at
    heterogeneous loci. Divide the weights by their total for probabilities. -/

namespace TripleDeficit

structure Row where
  miss : Nat
  hit : Nat

/-- A taxon is retained with probability numerator / denominator. Given the
    locus quality, the three taxon observations are independent. -/
def tripleRow (numerator denominator : Nat) : Row :=
  ⟨denominator ^ 3 - numerator ^ 3, numerator ^ 3⟩

/-- Weight of one specified Boolean history. -/
def weight : (rows : List Row) → (Fin rows.length → Bool) → Nat
  | [], _ => 1
  | row :: rest, history =>
      (if history ⟨0, by simp⟩ then row.hit else row.miss) * weight rest (fun i => history i.succ)

/-- Weighted sum over all Boolean histories with at most the given hit budget.
    The weight function is supplied separately to expose the full enumeration. -/
def enumerate : (n : Nat) → Nat → ((Fin n → Bool) → Nat) → Nat
  | 0, _, f => f Fin.elim0
  | n + 1, 0, f =>
      enumerate n 0 (fun tail => f (Fin.cases false tail))
  | n + 1, budget + 1, f =>
      enumerate n (budget + 1) (fun tail => f (Fin.cases false tail)) +
      enumerate n budget (fun tail => f (Fin.cases true tail))

private theorem enumerate_scale (n budget scale : Nat) (f : (Fin n → Bool) → Nat) :
    enumerate n budget (fun h => scale * f h) = scale * enumerate n budget f := by
  induction n generalizing budget with
  | zero => rfl
  | succ n ih =>
    cases budget <;> simp only [enumerate, ih, Nat.mul_add]

/-- Dynamic program for the same truncated weight. -/
def deficit : List Row → Nat → Nat
  | [], _ => 1
  | row :: rest, 0 => row.miss * deficit rest 0
  | row :: rest, budget + 1 =>
      row.miss * deficit rest (budget + 1) + row.hit * deficit rest budget

theorem deficit_eq_enumerate (rows : List Row) (budget : Nat) :
    deficit rows budget = enumerate rows.length budget (weight rows) := by
  induction rows generalizing budget with
  | nil => rfl
  | cons row rest ih =>
    cases budget <;> simp [deficit, enumerate, weight, enumerate_scale, ih]

theorem zero_hit_weight (rows : List Row) :
    deficit rows 0 = (rows.map Row.miss).foldr (· * ·) 1 := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [deficit, ih]

example : deficit [tripleRow 1 3, tripleRow 2 3, tripleRow 2 3] 1 = 17651 := by decide

end TripleDeficit
