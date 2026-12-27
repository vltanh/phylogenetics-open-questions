module

public import SplitHexagon.Defs

@[expose] public section
namespace SplitHexagon

abbrev V := Fin 16
abbrev Patch := Fin 8
abbrev Link := V × V × Color
abbrev Cell := V × V × V × V

def live (p : Patch) (x : V) : Bool :=
  decide (x.val < 13) || p.val.testBit (x.val-13)

def bits (x : V) : ℕ :=
  if h : x.val < 13 then fiveCode ⟨x.val,h⟩ else
    if x.val = 13 then 14 else if x.val = 14 then 3 else 8

def labelBit (i : Color) (x : V) : Bool :=
  if i.val < 4 then splitBit (3-i.val) (bits x) else x.val == i.val + 4

def distBits (x y : V) : ℕ :=
  (List.finRange 9).countP fun c => labelBit c x != labelBit c y

def liftLink (e : FiveEdge) : Link :=
  (e.1.castLE (by decide), e.2.1.castLE (by decide), e.2.2)

def links (p : Patch) : List Link :=
  (fiveEdges true).map liftLink ++
    (if live p 13 then [(0,13,2),(13,2,3)] else []) ++
    (if live p 14 then [(3,14,1),(14,5,2)] else []) ++
    (if live p 15 then [(6,15,0),(15,0,1)] else [])

def cells (p : Patch) : List Cell :=
  [(1,2,3,4),(4,5,6,7),(0,1,4,7)] ++
    (if live p 13 then [(0,13,2,1)] else []) ++
    (if live p 14 then [(3,14,5,4)] else []) ++
    (if live p 15 then [(6,15,0,7)] else [])

def xy (x : V) : ℤ × ℤ :=
  if h : x.val < 13 then fiveCoord ⟨x.val,h⟩ else
    if x.val = 13 then (0,2) else if x.val = 14 then (-4,1) else (-1,-2)

def area2 (a b c : V) : ℤ :=
  ((xy b).1-(xy a).1)*((xy c).2-(xy a).2) -
  ((xy b).2-(xy a).2)*((xy c).1-(xy a).1)

def outside (a b c d : ℤ) : Bool :=
  decide (max a b < min c d ∨ max c d < min a b)

def apart (a b c d : V) : Bool :=
  decide (0 < area2 a b c * area2 a b d ∨ 0 < area2 c d a * area2 c d b) ||
  outside (xy a).1 (xy b).1 (xy c).1 (xy d).1 ||
  outside (xy a).2 (xy b).2 (xy c).2 (xy d).2

def avoids (a b c : V) : Bool :=
  area2 a b c != 0 || outside (xy a).1 (xy b).1 (xy c).1 (xy c).1 ||
  outside (xy a).2 (xy b).2 (xy c).2 (xy c).2

def containsPair (e : Link) (a b : V) : Bool :=
  (e.1 == a && e.2.1 == b) || (e.1 == b && e.2.1 == a)

def perimeter (q : Cell) : List (V × V) :=
  let (a,b,c,d) := q
  [(a,b),(b,c),(c,d),(d,a)]

def countUses (p : Patch) (e : Link) : ℕ :=
  (cells p).countP fun q => (perimeter q).any fun ab => containsPair e ab.1 ab.2

def checksCell (p : Patch) (q : Cell) : Bool :=
  let (a,b,c,d) := q
  decide (0 < area2 a b c) &&
  (xy a).1+(xy c).1 == (xy b).1+(xy d).1 &&
  (xy a).2+(xy c).2 == (xy b).2+(xy d).2 &&
  (perimeter q).all (fun ab => (links p).any fun e => containsPair e ab.1 ab.2) &&
  (List.finRange 16).all fun x =>
    !live p x || [a,b,c,d].contains x ||
    (perimeter q).any fun ab => decide (area2 ab.1 ab.2 x < 0)

def route (p : Patch) (x y : V) : Bool :=
  (links p).any fun e =>
    (e.1 == x && distBits x y == distBits e.2.1 y + 1) ||
    (e.2.1 == x && distBits x y == distBits e.1 y + 1)

def additions (p : Patch) := ([13,14,15] : List V).countP (live p)

def joined (p : Patch) (x y : V) : Prop :=
  ∃ e ∈ links p, containsPair e x y = true

inductive DartWalk (p : Patch) : V → V → ℕ → Prop where
  | nil (x : V) : DartWalk p x x 0
  | cons {x y z : V} {l : ℕ} : joined p x y → DartWalk p y z l → DartWalk p x z (l+1)

end SplitHexagon
