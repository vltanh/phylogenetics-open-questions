module
public import WernQuartets.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets

abbrev Seed := FmTaxon × FmTaxon × FmTaxon × FmTaxon

def seedKey (q : FmQuartet) : Seed :=
  let a := min (q 0) (q 1)
  let b := max (q 0) (q 1)
  let c := min (q 2) (q 3)
  let d := max (q 2) (q 3)
  if a < c ∨ a = c ∧ b ≤ d then (a,b,c,d) else (c,d,a,b)

def seedFrequency (Q : List FmQuartet) (k : Seed) : ℕ :=
  (Q.map seedKey).count k

def seedsAt (Q : List FmQuartet) (m : ℕ) : Finset Seed :=
  (Q.map seedKey).toFinset.filter fun k => seedFrequency Q k = m

end WernQuartets
