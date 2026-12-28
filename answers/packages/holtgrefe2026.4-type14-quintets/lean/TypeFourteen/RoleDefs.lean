module

public import TypeFourteen.MSCDefs

@[expose] public noncomputable section
namespace TypeFourteen


/-- Labels 0,1,2 are top leaves in physical order. Labels 3,4,5 are b1,b2,b3. -/
abbrev Trio := Fin 6 × Fin 6 × Fin 6
abbrev Assignment := Trio × Trio
abbrev Coords (R : Type) := Fin 9 → R

def standard : Assignment := ((0,1,2),(3,4,5))

/-- Canonical assignments sort each triple by label. -/
def candidates : List Assignment :=
  [((0,1,2),(3,4,5)),
    ((0,1,3),(2,4,5)),
    ((0,1,4),(2,3,5)),
    ((0,1,5),(2,3,4)),
    ((0,2,3),(1,4,5)),
    ((0,2,4),(1,3,5)),
    ((0,2,5),(1,3,4)),
    ((0,3,4),(1,2,5)),
    ((0,3,5),(1,2,4)),
    ((0,4,5),(1,2,3)),
    ((1,2,3),(0,4,5)),
    ((1,2,4),(0,3,5)),
    ((1,2,5),(0,3,4)),
    ((1,3,4),(0,2,5)),
    ((1,3,5),(0,2,4)),
    ((1,4,5),(0,2,3)),
    ((2,3,4),(0,1,5)),
    ((2,3,5),(0,1,4)),
    ((2,4,5),(0,1,3)),
    ((3,4,5),(0,1,2))]

/-- Slots 0 through 6 run from L1 through L, a,b,c, R to R1. -/
def slot (s : Switch) : Fin 6 → ℕ :=
  ![2,3,4, if s 0 then 1 else 6, if s 1 then 0 else 6, if s 2 then 0 else 5]

/-- The switch indexed by the binary digits of r. -/
def choice (r : Fin 8) : Switch := fun i => r.val.testBit i.val

def cut (s : Switch) (a b c d : Fin 6) (i : Fin 6) : Bool :=
  let l := fun j => decide (slot s j ≤ i.val)
  (l a && l b && !l c && !l d) || (!l a && !l b && l c && l d)

/-- Coordinate order p1,p2,p3,k,X,x,y,Y,h for the three switches
followed by the survival of each path interval. -/
def contribution {R : Type} [CommRing R] (p : Coords R)
    (a b c d : Fin 6) (r : Fin 8) : R :=
  let s := choice r
  (∏ i : Fin 3, if s i then p (Fin.castAdd 6 i)
    else 1 - p (Fin.castAdd 6 i)) *
    (1 - ∏ i : Fin 6, if cut s a b c d i then p (Fin.natAdd 3 i) else 1)

/-- The ab|cd split weight with its common quartet background removed. -/
def signal {R : Type} [CommRing R] (p : Coords R) (a b c d : Fin 6) : R :=
  ∑ r : Fin 8, contribution p a b c d r

def testPoint {R : Type} [CommRing R] (p : Coords R) (t : Trio) (i : Fin 6) : R × R :=
  let (a,b,c) := t
  let y := signal p b i a c
  (signal p a i b c - y, signal p c i a b - y)

def testArea {R : Type} [CommRing R] (p : Coords R) (t : Assignment) : R :=
  let x := testPoint p t.1 t.2.1
  let y := testPoint p t.1 t.2.2.1
  let z := testPoint p t.1 t.2.2.2
  (y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)

def sample : Coords ℤ := ![2,3,4,4,2,3,2,3,2]

def certified (p : Coords ℝ) : Prop :=
  ∀ t ∈ candidates, t ≠ standard → testArea p t ≠ 0

end TypeFourteen
