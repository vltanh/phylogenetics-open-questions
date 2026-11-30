import Mathlib

noncomputable section

/-!
Canonical definitions for the source-reviewed, uncompiled proof draft.
Coordinates are ordered ab, ac, ad, ae, bc, bd, be, cd, ce, de.
The three polynomial maps below are the published Table 2 of
Allman--Degnan--Rhodes, BMB 80 (2018), 64--103. Their MSC interpretation
is cited background, not an axiom or a theorem asserted in this project.
-/

namespace UstarQuintet

abbrev Data := Fin 10 → ℝ

def total (q : Data) : ℝ :=
  q 0 + q 1 + q 2 + q 3 + q 4 + q 5 + q 6 + q 7 + q 8 + q 9

def rows (q : Data) : Fin 5 → ℝ := ![
  q 0 + q 1 + q 2 + q 3,
  q 0 + q 4 + q 5 + q 6,
  q 1 + q 4 + q 7 + q 8,
  q 2 + q 5 + q 7 + q 9,
  q 3 + q 6 + q 8 + q 9]

def ustar (q : Data) : Data := ![
  2 + rows q 0 + rows q 1 - 2 * q 0,
  2 + rows q 0 + rows q 2 - 2 * q 1,
  2 + rows q 0 + rows q 3 - 2 * q 2,
  2 + rows q 0 + rows q 4 - 2 * q 3,
  2 + rows q 1 + rows q 2 - 2 * q 4,
  2 + rows q 1 + rows q 3 - 2 * q 5,
  2 + rows q 1 + rows q 4 - 2 * q 6,
  2 + rows q 2 + rows q 3 - 2 * q 7,
  2 + rows q 2 + rows q 4 - 2 * q 8,
  2 + rows q 3 + rows q 4 - 2 * q 9]

/-- Recover a split from the three distances on its complementary triple. -/
def recoverSplits (d : Data) : Data := ![
  5 - (d 7 + d 8 + d 9) / 2,
  5 - (d 5 + d 6 + d 9) / 2,
  5 - (d 4 + d 6 + d 8) / 2,
  5 - (d 4 + d 5 + d 7) / 2,
  5 - (d 2 + d 3 + d 9) / 2,
  5 - (d 1 + d 3 + d 8) / 2,
  5 - (d 1 + d 2 + d 7) / 2,
  5 - (d 0 + d 3 + d 6) / 2,
  5 - (d 0 + d 2 + d 5) / 2,
  5 - (d 0 + d 1 + d 4) / 2]

def Within (ε : ℝ) (q q' : Data) : Prop :=
  ∀ i, |q i - q' i| ≤ ε

structure Parameters where
  x : ℝ
  y : ℝ
  z : ℝ

def Positive (p : Parameters) : Prop :=
  (0 < p.x ∧ p.x < 1) ∧ (0 < p.y ∧ p.y < 1) ∧ (0 < p.z ∧ p.z < 1)

def caterpillar (p : Parameters) : Data :=
  let X := p.x; let Y := p.y; let Z := p.z
  let V := X * Y ^ 3; let T := V * Z ^ 6; let U := X * Y
  ![1 - T/45 - V/9 - 2*X/3,
    -T/45 - V/9 + X/3,
    -T/45 + V/18 + U/6,
    T/30 + U/6,
    -T/45 - V/9 + X/3,
    -T/45 + V/18 + U/6,
    T/30 + U/6,
    -T/45 + V/18 - U/6 + Y/3,
    T/30 - U/6 + Y/3,
    1 + T/30 + V/6 - U/3 - 2*Y/3]

def balanced (p : Parameters) : Data :=
  let X := p.x; let Y := p.y; let Z := p.z
  let T := X * Y ^ 3 * Z; let U := X * Y * Z; let B := Y * Z
  ![1 - 2*T/15 - 2*X/3,
    -2*T/15 + X/3,
    T/30 + U/6,
    T/30 + U/6,
    -2*T/15 + X/3,
    T/30 + U/6,
    T/30 + U/6,
    T/30 - U/6 + B/3,
    T/30 - U/6 + B/3,
    1 + T/5 - U/3 - 2*B/3]

def pseudo (p : Parameters) : Data :=
  let X := p.x; let Y := p.y; let Z := p.z
  let U := X * Y; let T := U * Z ^ 6
  ![1 - T/45 - U/9 - 2*X/3,
    T/30 - U/6 + X/3,
    -T/45 + 2*U/9,
    -T/45 + 2*U/9,
    T/30 - U/6 + X/3,
    -T/45 + 2*U/9,
    -T/45 + 2*U/9,
    T/30 - U/6 + Y/3,
    T/30 - U/6 + Y/3,
    1 - T/45 - U/9 - 2*Y/3]

def catX (q : Data) : ℝ := 1 - q 0 + q 1
def catV (q : Data) : ℝ := (5*catX q - 15*q 1)/2 + 3*(q 2 - q 3)
def catT (q : Data) : ℝ := catV q - 18*(q 2 - q 3)
def catU (q : Data) : ℝ := 6*q 3 - catT q/5
def catY (q : Data) : ℝ := 3*(q 7 - q 2) + catU q
def catZ6 (q : Data) : ℝ := catT q / catV q
def catB (q : Data) : ℝ := 3*catX q - 9*q 1
def catC (q : Data) : ℝ := 6*q 7 + 2*catB q/3

def balX (q : Data) : ℝ := 1 - q 0 + q 1
def balT (q : Data) : ℝ := 5*(balX q - 3*q 1)/2
def balU (q : Data) : ℝ := 6*q 2 - balT q/5
def balY2 (q : Data) : ℝ := balT q / balU q
def balZ2 (q : Data) : ℝ := (balU q)^3 / ((balX q)^2 * balT q)

def pcA (q : Data) : ℝ := 3*(1 - q 0 + q 2)
def pcB (q : Data) : ℝ := 3*(1 - q 9 + q 2)
def pcDelta (q : Data) : ℝ := (pcA q - pcB q)/2
noncomputable def pcH (q : Data) : ℝ :=
  Real.sqrt ((pcDelta q)^2 + 2*pcA q + 2*pcB q + 4)
noncomputable def pcX (q : Data) : ℝ := (pcH q + pcDelta q - 2)/2
noncomputable def pcY (q : Data) : ℝ := (pcH q - pcDelta q - 2)/2
noncomputable def pcZ6 (q : Data) : ℝ := 10 - 45*q 2/(pcX q * pcY q)

/-- Reverse a,b,c,d,e to e,d,c,b,a. -/
def reverseData (q : Data) : Data := ![q 9,q 8,q 6,q 3,q 7,q 5,q 2,q 4,q 1,q 0]
def swapDE (q : Data) : Data := ![q 0,q 1,q 3,q 2,q 4,q 6,q 5,q 8,q 7,q 9]

inductive Root where
  | a | b | c | d | e | ab | de
  deriving DecidableEq, Fintype

/-- All seven roots of the skeleton whose cherries are ab and de. -/
def model (r : Root) (p : Parameters) : Data :=
  match r with
  | .a => reverseData (caterpillar p)
  | .b => reverseData (swapDE (caterpillar p))
  | .c => pseudo p
  | .d => swapDE (caterpillar p)
  | .e => caterpillar p
  | .ab => reverseData (balanced p)
  | .de => balanced p

def leftSignal (q : Data) : ℝ := q 1 - q 4
def rightSignal (q : Data) : ℝ := q 7 - q 8
def middleSignal (q : Data) : ℝ := q 0 + q 1 + q 4 - q 9 - q 7 - q 8

def RootSignature (r : Root) (q : Data) : Prop :=
  match r with
  | .a => leftSignal q < 0 ∧ rightSignal q = 0
  | .b => 0 < leftSignal q ∧ rightSignal q = 0
  | .c => leftSignal q = 0 ∧ rightSignal q = 0 ∧ middleSignal q = 0
  | .d => leftSignal q = 0 ∧ rightSignal q < 0
  | .e => leftSignal q = 0 ∧ 0 < rightSignal q
  | .ab => leftSignal q = 0 ∧ rightSignal q = 0 ∧ middleSignal q < 0
  | .de => leftSignal q = 0 ∧ rightSignal q = 0 ∧ 0 < middleSignal q

def catGap (p : Parameters) : ℝ := p.x * p.y^3 * (1-p.z^6)/18
def balGap (p : Parameters) : ℝ := 2*p.x*p.y*p.z*(1-p.y^2)/3

/-- A binary unrooted quintet is encoded by its two disjoint cherries. -/
def geneSplits (t : Fin 15) : Data :=
  ![![1,0,0,0,0,0,0,1,0,0],
    ![1,0,0,0,0,0,0,0,1,0],
    ![1,0,0,0,0,0,0,0,0,1],
    ![0,1,0,0,0,1,0,0,0,0],
    ![0,1,0,0,0,0,1,0,0,0],
    ![0,1,0,0,0,0,0,0,0,1],
    ![0,0,1,0,1,0,0,0,0,0],
    ![0,0,1,0,0,0,1,0,0,0],
    ![0,0,1,0,0,0,0,0,1,0],
    ![0,0,0,1,1,0,0,0,0,0],
    ![0,0,0,1,0,1,0,0,0,0],
    ![0,0,0,1,0,0,0,1,0,0],
    ![0,0,0,0,1,0,0,0,0,1],
    ![0,0,0,0,0,1,0,0,1,0],
    ![0,0,0,0,0,0,1,1,0,0]] t

def geneDistances (t : Fin 15) : Data := ustar (geneSplits t)

def weightedData (w : Fin 15 → ℝ) (f : Fin 15 → Data) : Data :=
  fun i => ∑ t, w t * f t i

/- Literal recursive trees for the six-taxon information-loss witness. -/
inductive Tree where
  | tip (label : ℕ)
  | fork (left right : Tree)
  deriving DecidableEq, Repr

def Tree.labels : Tree → List ℕ
  | .tip a => [a]
  | .fork l r => l.labels ++ r.labels

def Tree.contains (t : Tree) (a : ℕ) : Bool := decide (a ∈ t.labels)

def Tree.depth : Tree → ℕ → ℕ
  | .tip _, _ => 0
  | .fork l r, a => if l.contains a then l.depth a + 1 else r.depth a + 1

/-- Exact leaf-path length for distinct-labelled rooted binary trees. -/
def Tree.distance : Tree → ℕ → ℕ → ℕ
  | .tip _, _, _ => 0
  | .fork l r, a, b =>
    if a = b then 0
    else if l.contains a && l.contains b then l.distance a b
    else if r.contains a && r.contains b then r.distance a b
    else if l.contains a then l.depth a + r.depth b + 2
    else r.depth a + l.depth b + 2

/-- Attach leaf 5 directly to the old root, making its degree three. -/
def outgroupDistance (t : Tree) (a b : Fin 6) : ℕ :=
  if a = b then 0
  else if a.val = 5 then t.depth b.val + 1
  else if b.val = 5 then t.depth a.val + 1
  else t.distance a.val b.val

def Tree.hasCherry : Tree → ℕ → ℕ → Bool
  | .tip _, _, _ => false
  | .fork (.tip a) (.tip b), x, y => decide ((a = x ∧ b = y) ∨ (a = y ∧ b = x))
  | .fork l r, x, y => l.hasCherry x y || r.hasCherry x y

def firstLaw : Fin 3 → Tree := ![
  .fork (.fork (.fork (.fork (.tip 0) (.tip 1)) (.tip 2)) (.tip 3)) (.tip 4),
  .fork (.fork (.fork (.fork (.tip 0) (.tip 4)) (.tip 3)) (.tip 2)) (.tip 1),
  .fork (.fork (.fork (.tip 1) (.tip 3)) (.fork (.tip 2) (.tip 4))) (.tip 0)]

def secondLaw : Fin 3 → Tree := ![
  .fork (.fork (.fork (.fork (.tip 0) (.tip 1)) (.tip 3)) (.tip 2)) (.tip 4),
  .fork (.fork (.fork (.fork (.tip 0) (.tip 4)) (.tip 2)) (.tip 3)) (.tip 1),
  .fork (.fork (.fork (.tip 1) (.tip 2)) (.fork (.tip 3) (.tip 4))) (.tip 0)]

def distanceSum (law : Fin 3 → Tree) (a b : Fin 6) : ℕ :=
  outgroupDistance (law 0) a b + outgroupDistance (law 1) a b +
    outgroupDistance (law 2) a b

def cherry13Count (law : Fin 3 → Tree) : ℕ :=
  (if (law 0).hasCherry 1 3 then 1 else 0) +
  (if (law 1).hasCherry 1 3 then 1 else 0) +
  (if (law 2).hasCherry 1 3 then 1 else 0)

end UstarQuintet
