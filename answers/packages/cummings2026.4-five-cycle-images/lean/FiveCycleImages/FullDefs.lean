module

public import FiveCycleImages.Defs

@[expose] public noncomputable section

namespace FiveCycleImages


/-- Table 1 order, with zero-based indices. -/
abbrev CF := Fin 15 → ℝ

def mirror (u : CF) : CF :=
  ![u 11, u 10, u 9, u 8, u 7, u 6, u 5, u 4, u 3, u 2, u 1, u 0, u 12, u 13, u 14]

/-- Linear observation coordinates for index 0. -/
def reduce0 (u : CF) : Obs9 :=
  ![3*u 9 - 3*u 10 - 3*u 14 + 9*u 5 + 6*u 7 + 3*u 8,
    3*u 9 + 3*u 14 + 3*u 2 + 3*u 5 + 3*u 7,
    u 0 + 2*u 12 + 4*u 14 + 2*u 2 - 6*u 5 - u 7 - 2*u 8,
    3*u 9 - 3*u 10 - 3*u 14 + 12*u 5 + 6*u 7,
    6*u 14 + 3*u 2 - 9*u 5,
    3*u 12 + 3*u 14 - 3*u 5 - 3*u 8,
    6*u 14 - 6*u 5,
    3*u 9 - 3*u 10 - 3*u 14 + 18*u 5,
    -15*u 9 + 15*u 10 + 15*u 14]

/-- Inverse affine coordinates on the model flat for index 0. -/
def expand0 (q : Obs9) : CF :=
  ![q 2 + q 3/6 - 2*q 4/3 - 2*q 5/3 + q 6/3 - q 7/9 + q 8/90,
    q 4/3 - q 6/3 + q 7/18 + q 8/90,
    q 4/3 - q 6/3 + q 7/18 + q 8/90,
    q 3/6 + q 5/3 - q 6/6 - q 7/18 - 2*q 8/45,
    q 7/18 + q 8/90,
    q 7/18 + q 8/90,
    q 3/6 + q 6/6 - q 7/18 - 2*q 8/45,
    q 3/6 - q 7/9 + q 8/90,
    q 0/3 - q 3/3 + q 7/18 + q 8/90,
    q 1/3 - q 3/6 - q 4/3 + q 6/6 - q 7/18 - 2*q 8/45,
    q 1/3 - q 3/6 - q 4/3 - q 7/9 + q 8/90,
    -2*q 0/3 - 2*q 1/3 - q 2 + q 3/3 + 2*q 4/3 + q 7/18 + q 8/90 + 1,
    q 0/3 - q 3/3 + q 5/3 - q 6/6 + q 7/18 + q 8/90,
    q 6/6 + q 7/18 + q 8/90,
    q 6/6 + q 7/18 + q 8/90]

/-- Linear observation coordinates for index 1. -/
def reduce1 (u : CF) : Obs8 :=
  ![6*u 9 - 6*u 10 - 9*u 14 + 6*u 7 + 3*u 8,
    3*u 9 + 6*u 14 + 3*u 2 + 3*u 7,
    u 0 - 3*u 9 + 3*u 10 + 2*u 12 + 13*u 14 + 2*u 2 - u 7 - 2*u 8,
    6*u 9 - 6*u 10 - 6*u 14 + 6*u 7,
    -3*u 9 + 3*u 10 + 12*u 14 + 3*u 2,
    -3*u 9 + 3*u 10 + 3*u 12 + 15*u 14 - 3*u 8,
    -3*u 9 + 3*u 10 + 15*u 14,
    15*u 9 - 15*u 10 + 15*u 14]

/-- Inverse affine coordinates on the model flat for index 1. -/
def expand1 (q : Obs8) : CF :=
  ![q 2 + q 3/6 - 2*q 4/3 - 2*q 5/3 + 4*q 6/9 - 2*q 7/45,
    q 4/3 - 5*q 6/18 + q 7/90,
    q 4/3 - 5*q 6/18 + q 7/90,
    q 3/6 + q 5/3 - 5*q 6/18 + q 7/90,
    q 6/18 + q 7/90,
    q 6/18 + q 7/90,
    q 3/6 + q 6/18 + q 7/90,
    q 3/6 + q 6/9 - 2*q 7/45,
    q 0/3 - q 3/3 + q 6/18 + q 7/90,
    q 1/3 - q 3/6 - q 4/3 + q 6/18 + q 7/90,
    q 1/3 - q 3/6 - q 4/3 + q 6/9 - 2*q 7/45,
    -2*q 0/3 - 2*q 1/3 - q 2 + q 3/3 + 2*q 4/3 + q 6/18 + q 7/90 + 1,
    q 0/3 - q 3/3 + q 5/3 - 5*q 6/18 + q 7/90,
    q 6/18 + q 7/90,
    q 6/18 + q 7/90]

/-- Linear observation coordinates for index 4. -/
def reduce4 (u : CF) : Obs9 :=
  ![9*u 9 - 9*u 10 - 9*u 14 + 9*u 5 + 6*u 7 + 3*u 8,
    3*u 9 + 3*u 14 + 3*u 2 + 3*u 5 + 3*u 7,
    u 0 - 6*u 9 + 6*u 10 + 2*u 12 + 10*u 14 + 2*u 2 - 6*u 5 - u 7 - 2*u 8,
    9*u 9 - 9*u 10 - 9*u 14 + 12*u 5 + 6*u 7,
    -6*u 9 + 6*u 10 + 12*u 14 + 3*u 2 - 9*u 5,
    -6*u 9 + 6*u 10 + 3*u 12 + 9*u 14 - 3*u 5 - 3*u 8,
    -6*u 9 + 6*u 10 + 12*u 14 - 6*u 5,
    9*u 9 - 9*u 10 - 9*u 14 + 18*u 5,
    -9*u 9 + 9*u 10 + 9*u 14]

/-- Inverse affine coordinates on the model flat for index 4. -/
def expand4 (q : Obs9) : CF :=
  ![q 2 + q 3/6 - 2*q 4/3 - 2*q 5/3 + q 6/3 - q 7/9 + q 8/18,
    q 4/3 - q 6/3 + q 7/18 + q 8/18,
    q 4/3 - q 6/3 + q 7/18 + q 8/18,
    q 3/6 + q 5/3 - q 6/6 - q 7/18 - q 8/9,
    q 7/18 + q 8/18,
    q 7/18 + q 8/18,
    q 3/6 + q 6/6 - q 7/18 - q 8/9,
    q 3/6 - q 7/9 + q 8/18,
    q 0/3 - q 3/3 + q 7/18 + q 8/18,
    q 1/3 - q 3/6 - q 4/3 + q 6/6 - q 7/18 - q 8/9,
    q 1/3 - q 3/6 - q 4/3 - q 7/9 + q 8/18,
    -2*q 0/3 - 2*q 1/3 - q 2 + q 3/3 + 2*q 4/3 + q 7/18 + q 8/18 + 1,
    q 0/3 - q 3/3 + q 5/3 - q 6/6 + q 7/18 - q 8/18,
    q 6/6 + q 7/18 - q 8/18,
    q 6/6 + q 7/18 - q 8/18]

/-- Linear observation coordinates for index 5. -/
def reduce5 (u : CF) : Obs9 :=
  ![18*u 9 - 18*u 10 - 18*u 14 + 9*u 5 + 6*u 7 + 3*u 8,
    3*u 9 + 3*u 14 + 3*u 2 + 3*u 5 + 3*u 7,
    u 0 - 15*u 9 + 15*u 10 + 2*u 12 + 19*u 14 + 2*u 2 - 6*u 5 - u 7 - 2*u 8,
    18*u 9 - 18*u 10 - 18*u 14 + 12*u 5 + 6*u 7,
    -15*u 9 + 15*u 10 + 21*u 14 + 3*u 2 - 9*u 5,
    -15*u 9 + 15*u 10 + 3*u 12 + 18*u 14 - 3*u 5 - 3*u 8,
    18*u 9 - 18*u 10 - 18*u 14 + 18*u 5,
    -15*u 9 + 15*u 10 + 21*u 14 - 6*u 5,
    -15*u 9 + 15*u 10 + 15*u 14]

/-- Inverse affine coordinates on the model flat for index 5. -/
def expand5 (q : Obs9) : CF :=
  ![q 2 + q 3/6 - 2*q 4/3 - 2*q 5/3 - q 6/9 + q 7/3 + q 8/15,
    q 4/3 + q 6/18 - q 7/3 + q 8/15,
    q 4/3 + q 6/18 - q 7/3 + q 8/15,
    q 3/6 + q 5/3 - q 6/18 - q 7/6 - q 8/10,
    q 6/18 + q 8/15,
    q 6/18 + q 8/15,
    q 3/6 - q 6/18 + q 7/6 - q 8/10,
    q 3/6 - q 6/9 + q 8/15,
    q 0/3 - q 3/3 + q 6/18 + q 8/15,
    q 1/3 - q 3/6 - q 4/3 - q 6/18 + q 7/6 - q 8/10,
    q 1/3 - q 3/6 - q 4/3 - q 6/9 + q 8/15,
    -2*q 0/3 - 2*q 1/3 - q 2 + q 3/3 + 2*q 4/3 + q 6/18 + q 8/15 + 1,
    q 0/3 - q 3/3 + q 5/3 + q 6/18 - q 7/6 - q 8/10,
    q 6/18 + q 7/6 - q 8/10,
    q 6/18 + q 7/6 - q 8/10]

/-- Linear observation coordinates for index 6. -/
def reduce6 (u : CF) : Obs8 :=
  ![9*u 14 - 3*u 5 + 6*u 7 + 3*u 8,
    3*u 10 + 3*u 14 + 3*u 2 + 3*u 5 + 3*u 7,
    u 0 + 2*u 12 - 8*u 14 + 2*u 2 + 6*u 5 - u 7 - 2*u 8,
    3*u 12 - 9*u 14 + 9*u 5 - 3*u 8,
    9*u 14 + 6*u 7,
    -6*u 14 + 3*u 2 + 3*u 5,
    -6*u 14 + 6*u 5,
    15*u 14]

/-- Inverse affine coordinates on the model flat for index 6. -/
def expand6 (q : Obs8) : CF :=
  ![q 2 - 2*q 3/3 + q 4/6 - 2*q 5/3 + q 6/3 - q 7/10,
    q 5/3 - q 6/6 + q 7/15,
    q 5/3 - q 6/6 + q 7/15,
    q 3/3 + q 4/6 - q 6/3 - q 7/10,
    q 6/6 + q 7/15,
    q 6/6 + q 7/15,
    q 4/6 - q 7/10,
    q 4/6 - q 7/10,
    q 0/3 - q 4/3 + q 6/6 + q 7/15,
    q 1/3 - q 4/6 - q 5/3 - q 7/10,
    q 1/3 - q 4/6 - q 5/3 - q 7/10,
    -2*q 0/3 - 2*q 1/3 - q 2 + q 4/3 + 2*q 5/3 + q 6/6 + q 7/15 + 1,
    q 0/3 + q 3/3 - q 4/3 - q 6/3 + q 7/15,
    q 7/15,
    q 7/15]


/-- Direct rows of the stochastic image test. -/
inductive Row
  | B | C | AB | BC | CD
  deriving DecidableEq

/-- The archive index of a directed root placement or its reflection. -/
def archive (j : Row) (rev : Bool) : ℕ :=
  match j with
  | .B => if rev then 3 else 0
  | .C => if rev then 2 else 1
  | .AB => if rev then 8 else 4
  | .BC => if rev then 7 else 5
  | .CD => 6

def rowDomain (j : Row) : Params → Prop :=
  match j with
  | .B | .AB => domain04
  | .C => domain1
  | .BC => domain5
  | .CD => domain6

def orient (rev : Bool) (u : CF) : CF := if rev then mirror u else u

/-- Choose the effective parameters in the direct orientation. -/
def render (j : Row) (rev : Bool) (p : Params) : CF :=
  orient rev (match j with
  | .B => expand0 (output04 false p)
  | .C => expand1 (output1 p)
  | .AB => expand4 (output04 true p)
  | .BC => expand5 (output5 p)
  | .CD => expand6 (output6 p))

/-- Full-vector membership. The reconstruction equality tests the affine flat. -/
def fits (j : Row) (rev : Bool) (u : CF) : Prop :=
  let v := orient rev u
  match j with
  | .B => expand0 (reduce0 v) = v ∧ member04 false (reduce0 v)
  | .C => expand1 (reduce1 v) = v ∧ member1 (reduce1 v)
  | .AB => expand4 (reduce4 v) = v ∧ member04 true (reduce4 v)
  | .BC => expand5 (reduce5 v) = v ∧ member5 (reduce5 v)
  | .CD => expand6 (reduce6 v) = v ∧ member6 (reduce6 v)

end FiveCycleImages
