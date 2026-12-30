module

public import BoundaryTrees.Cycles

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

def Cycle.pattern (C : Cycle X) (x : X) : Bool × (Fin C.n → Bool) :=
  (decide (x ∈ C.hub),fun i => decide (x ∈ C.left i))

def Cycle.classes (C : Cycle X) := univ.image C.pattern

def Cycle.point (C : Cycle X) (x : X) : Fin (Fintype.card ↥C.classes) :=
  Fintype.equivFin ↥C.classes ⟨C.pattern x,mem_image_of_mem C.pattern (mem_univ x)⟩

def Cycle.group (C : Cycle X) (o : X) (s : Finset X) := (canonical o s).image C.point

def Cycle.sides (C : Cycle X) (o : X) (w : Fin 1 → Bool) :
    Fin (C.n+2) → Finset (Fin (Fintype.card ↥C.classes)) :=
  Fin.cons (if w 0 then C.group o C.hub else ∅)
    (Fin.cons (if w 0 then ∅ else C.group o C.hub)
      (fun i => if w 0 then C.group o (C.right i) else C.group o (C.left i)))

def Cycle.block (C : Cycle X) (o : X) : Block X where
  size := Fintype.card ↥C.classes
  port := C.point
  events := 1
  edges := C.n+2
  side := C.sides o

def CycleData.setting (b : CycleData C) (o : X) : Setting (C.block o) where
  mix := fun _ => b.prob
  spec := show Fin (C.n+2) → Spectrum from Fin.cons b.d (Fin.cons b.e b.back)

def Cycle.read (C : Cycle X) (o : X) (s : Setting (C.block o)) : CycleData C where
  prob := s.mix (0 : Fin 1)
  d := s.spec (0 : Fin (C.n+2))
  e := s.spec (Fin.succ (0 : Fin (C.n+1)))
  back := fun i => s.spec i.succ.succ

def Layout.network (H : Layout X o) : Network X where
  free := H.base.sides
  proper := H.base.nonempty
  count := H.count
  block := fun i => (H.cycle i).block o

end
end BoundaryTrees
