module

public import SixTaxonRoot.Defs

@[expose] public section
noncomputable section
namespace SixTaxonRoot

/-- Mask of the pair fixing each unrooted quartet resolution. -/
def quartetMask (i : Fin 3) : ℕ := if i = 0 then 3 else if i = 1 then 5 else 9

/-- Success on the first merger among the given distinct pendant lineages. -/
def firstPair (g : List ℕ) (i : Fin 3) : ℝ :=
  let m := quartetMask i
  let wins := (merges g).filter (fun p => p.contains m || p.contains (15 ^^^ m))
  (wins.length : ℝ) / pairCount g.length

def quartetFork (u v : ℝ) (i : Fin 3) : ℝ :=
  (1 - u * v) * (if i = 0 then 1 else 0) + u * v * firstPair [1, 2, 4, 8] i

def quartetChain (a b : ℝ) (i : Fin 3) : ℝ :=
  (1 - a) * (if i = 0 then 1 else 0) +
    a * ((1 - b) * firstPair [1, 2, 4] i + b * firstPair [1, 2, 4, 8] i)

end SixTaxonRoot
