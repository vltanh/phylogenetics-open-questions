module
public import SiteFilter.Counts
@[expose] public noncomputable section
namespace SiteFilter
open Finset


variable {S : Type} [DecidableEq S]

def change (a b : S) : ℕ := if a = b then 0 else 1

def steps (a b c d x y : S) :=
  change a x + change b x + change x y + change c y + change d y

def score (a b c d : S) :=
  change a b + change c d + if a = c ∨ a = d ∨ b = c ∨ b = d then 0 else 1

def supports (a b c d : S) : ℕ := if a = b ∧ c = d ∧ a ≠ c then 1 else 0

variable [Fintype S]

def paint (π : S → ℝ) (ok left right : Bool) :=
  if ok then ∑ i, ∑ j, if i = j then 0 else
      π i ^ (if left then 1 else 2 : ℕ) * π j ^ (if right then 1 else 2 : ℕ)
  else 0

end SiteFilter
