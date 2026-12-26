module
public import CompartmentProfiles.Defs

@[expose] public section

namespace CompartmentProfiles

open _root_.CompartmentProfiles.Tree

inductive RootMask
  | zero
  | one
  | both

open RootMask

def mergeMask : RootMask → RootMask → RootMask × ℕ
  | both, m => (m, 0)
  | m, both => (m, 0)
  | zero, zero => (zero, 0)
  | one, one => (one, 0)
  | _, _ => (both, 1)

abbrev FitchSummary := RootMask × ℕ

def binaryTip (b : Bool) : FitchSummary :=
  (if b then one else zero, 0)

def combineRoots (s t : FitchSummary) : FitchSummary :=
  let m := mergeMask s.1 t.1
  (m.1, s.2 + t.2 + m.2)

def maskCost (s : FitchSummary) (p : Bool) : ℕ :=
  s.2 + match s.1, p with
    | zero, true => 1
    | one, false => 1
    | _, _ => 0

def fitchFold {X : Type} (f : X → FitchSummary) : Tree X → FitchSummary
  | leaf x => f x
  | fork l r => combineRoots (fitchFold f l) (fitchFold f r)

def graft {X I : Type} (groups : I → Tree X) : Tree I → Tree X
  | leaf i => groups i
  | fork l r => fork (graft groups l) (graft groups r)

end CompartmentProfiles
