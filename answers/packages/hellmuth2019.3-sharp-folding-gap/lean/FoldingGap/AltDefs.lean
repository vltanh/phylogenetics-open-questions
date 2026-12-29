module

public import FoldingGap.FigBaseDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure

abbrev WidePt := Fin 12
abbrev ThinPt := Fin 15

def wide : Graph WidePt Tax where
  root := 0
  top := 1
  leaf := ![7,8,9,10,11]
  parents := ![[],[0],[1],[1,2],[1],[2,4],[2,4],[3],[2],[5],[6],[4]]
  children := ![[1],[2,3,4],[3,5,6,8],[7],[5,6,11],[9],[10],[],[],[],[],[]]
  rank := Fin.val

def wideMap : Placement Id WidePt where
  tail := ![1,1,2,4,6,4,4]
  head := ![1,2,2,4,10,11,11]

def thin : Graph ThinPt Tax where
  root := 0
  top := 1
  leaf := ![10,11,12,13,14]
  parents := ![[],[0],[1,1],[1,2],[3],[1,4],[1,4],[1,4],[1,4],[1,4],[5],[6],[7],[8],[9]]
  children := ![[1],[2,2,3,5,6,7,8,9],[3],[4],[5,6,7,8,9],[10],[11],[12],[13],[14],
                [],[],[],[],[]]
  rank := Fin.val

def thinMap : Placement Id ThinPt where
  tail := ![1,3,4,4,8,9,9]
  head := ![1,4,4,4,13,14,14]

end Figure

end FoldingGap
