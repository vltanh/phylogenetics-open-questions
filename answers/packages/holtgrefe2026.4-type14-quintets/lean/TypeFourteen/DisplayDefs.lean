module

public import TypeFourteen.Defs

@[expose] public noncomputable section
namespace TypeFourteen

def allLeft : Switch := fun _ => true

def allRight : Switch := fun _ => false

def flipped (s : Switch) : Switch := fun i => !(s i)

/-- Bottom leaves occupy bits 0, 1 and 2. The consecutive top leaves follow. -/
def mask (s : Switch) : ℕ :=
  (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0)

/-- Delete pendant or empty sides and identify complementary cut masks. -/
def splits (total : ℕ) (sides : List ℕ) : Finset ℕ :=
  let internal := fun t : ℕ => t &&& (t-1) != 0
  ((sides.filter fun t => internal t && internal (total-t)).map fun t => min t (total-t)).toFinset

/-- Internal splits from the side edges, terminal edges of the top path and its central edge. -/
def five (rev : Bool) (s : Switch) : Finset ℕ :=
  let m := mask s
  let r := 7 - m
  splits 31 [m &&& 6, r &&& 3, m, r, m + (if rev then 16 else 8)]

def six (rev : Bool) (s : Switch) : Finset ℕ :=
  let m := mask s
  let r := 7 - m
  splits 63 [m &&& 6, r &&& 3, m, r, m + (if rev then 32 else 8), r + (if rev then 8 else 32)]

def law (code : Switch → Finset ℕ) (p : Inheritance) (t : Finset ℕ) : ℝ :=
  ∑ s : Switch, if code s = t then switchMass p s else 0

def fiveTV (p q : Inheritance) : ℝ :=
  (∑ s : Switch, |law (five false) p (five false s) -
      law (five true) q (five false s)|) / 2

def witnessMass (rev : Bool) (f : Finset ℕ → ℝ) : ℝ :=
  f (six rev allLeft) + f (six rev allRight)

def isolated (i : Fin 3) : Switch := fun j => decide (i = j)

/-- Probability that the sole top label pairs with bottom label i. -/
def oneTop (p : Inheritance) (i : Fin 3) : ℝ :=
  switchMass p (isolated i) + switchMass p (flipped (isolated i)) +
    (if i = 0 then leftMass p else 0) + (if i = 2 then rightMass p else 0)

def quartetAcross (large : Bool) (p q : Inheritance) : Prop :=
  quartetMixedAgrees p (complement q) ∧ oneTop p = oneTop q ∧
    (large = true → p = complement q)

end TypeFourteen
