module

public import FoldingGap.OutputDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure


abbrev Id := Fin 7
abbrev Tax := Fin 5
abbrev Pt := Fin 10

def input : Gene Id Tax where
  root := 0
  branch := ![{1,2,3},∅,∅,{4,5},∅,{6},∅]
  buds := ![[], [0,1,1], [1,2,2,3], [], [3,3], [4], [4,4]]
  tick := Fin.val
  colors := ![univ,{0,1},{1,2,3},{3,4},{3},{4},{4}]
  spec i := i = 0 ∨ i = 2 ∨ i = 3

def host : Graph Pt Tax where
  root := 0
  top := 1
  leaf := ![5,6,7,8,9]
  parents := ![[],[0],[1],[1],[2,3],[2],[2],[2],[4],[3]]
  children := ![[1],[2,3],[5,6,7,4],[4,9],[8],[],[],[],[],[]]
  rank := Fin.val

def location : Placement Id Pt where
  tail := ![1,1,2,3,4,3,3]
  head := ![1,2,2,3,8,9,9]


def requests (a b c : Tax) :=
  (a,b,c) ∈ ([(0,1,2),(0,1,3),(1,2,3),(1,3,4),(2,3,4)] : List (Tax × Tax × Tax))

def parallelHost : Graph Pt Tax where
  root := 0
  top := 1
  leaf := ![5,6,7,8,9]
  parents := ![[],[0],[1,1],[1,2],[3],[4],[4],[4],[4],[4]]
  children := ![[1],[2,2,3],[3],[4],[5,6,7,8,9],[],[],[],[],[]]
  rank := Fin.val

def alternate : Placement Id Pt where
  tail := ![1,3,4,4,4,4,4]
  head := ![1,4,4,4,8,9,9]

end Figure

end FoldingGap
