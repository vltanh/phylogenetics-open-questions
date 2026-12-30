module

public import TripletMax.Optimal
public import TripletMax.Minus
public import TripletMax.Comb
public meta import TripletMax.CombDefs
public meta import TripletMax.SparseDefs

@[expose] public section

open TripletMax Tree

def report (name : String) (values : List Nat) : IO Unit :=
  IO.println (String.intercalate " " (name :: values.map toString))

def main : IO Unit := do
  let X : Clade := {0,1,2,3}
  let a := fork (fork (leaf 0) (leaf 1)) (fork (leaf 2) (leaf 3))
  let t := fork (leaf 3) (fork (leaf 1) (fork (leaf 0) (leaf 2)))
  let p : Family := [a, a, t]
  let q : Triple := ⟨0,1,2,by decide,by decide⟩
  let u : Triple := ⟨1,2,3,by decide,by decide⟩
  let f : Profile := [⟨q,.ab⟩,⟨q,.ab⟩,⟨u,.bc⟩]
  let c : List Goal := [.D,.L,.DL,.DC,.RF]
  report "complete" (c.map fun g => total g t p)
  report "minus" (c.map fun g => minusTotal g t (complement f))
  report "rf" [bestRF p X, bestRF [gene q .ab,gene q .bc] q.labels]
  let E : Edges := [(0,1),(0,2),(1,2)]
  let V : Clade := q.labels
  let h := universeOf V E
  let s := fill h (cherryGene (0,2))
  report "dup" [h.card,total .D s (dupInput V E)]
  report "pair" [total .DC a (withTaxa X E),price (cut E) a]
  report "paths" [clearRun {{0,1},{0,2,3}} {0} X,safe (freq p) {0} X]
  for goal in [Goal.L, .DL, .DC] do
    let b := dupWeight goal
    let G := guarded X E 3 0 1 b
    report "guard" [total goal t G, debit goal G, benchmark E.length X.card b,
      sumPosition E [1,0,2]]
