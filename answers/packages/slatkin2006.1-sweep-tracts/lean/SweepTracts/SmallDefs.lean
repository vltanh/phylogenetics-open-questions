module

public import SweepTracts.ThresholdDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

/-- In the population of size two, k counts the internal generations with
equal parents. The root assignment r is a sister pair, an outgroup pair
or a triple collision. The Boolean mark resolves the triple. -/
abbrev SmallState := Fin 4 × Fin 3 × Bool

def pairCount (a b c : Bool) : Fin 4 :=
  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)

def rootClass (a b c : Bool) : Fin 3 := if a = b then if b = c then 2 else 0 else 1

def smallGood (s : SmallState) : Bool :=
  decide (0 < s.1.val) || (s.2.1 == 0) || ((s.2.1 == 2) && s.2.2)

def rateTo (z y : SmallState) (a : ℝ) : ℝ := if z = y then a else 0

def smallRate (x y : SmallState) : ℝ :=
  let k := x.1
  let r := x.2.1
  let j := x.2.2
  rateTo (k-1,r,j) y k.val + rateTo (k+1,r,j) y (3-k.val:ℝ) +
  rateTo (k,0,j) y (1/2) + rateTo (k,1,j) y 1 + rateTo (k,2,j) y (1/2) +
  rateTo (k,r,!j) y (if j then 2/3 else 1/3)

def rootWeight (r : Fin 3) (j : Bool) : ℝ :=
  (if r = 1 then 2 else 1) * (if j then 1 else 2) / 12

def slowLaw (s : SmallState) : ℝ :=
  (if s.1 = 1 then 1 else 0) * rootWeight s.2.1 s.2.2

def fastLaw (s : SmallState) : ℝ :=
  (if s.1 = 0 then 0 else if s.1 = 2 then 1/2 else 1/4) * rootWeight s.2.1 s.2.2

def smallLaw (s : SmallState) : ℝ :=
  (if s.1 = 0 ∨ s.1 = 3 then 1/8 else 3/8) * rootWeight s.2.1 s.2.2

def smallNeutral : SmallState → ℝ := conditioned smallLaw smallGood (11/12)

def smallNumerator (s : SmallState) : ℝ :=
  match s.1.val, s.2.1.val, s.2.2 with
  | 0, 0, false => 49160070
  | 0, 0, true => 55424070
  | 0, 1, false => 0
  | 0, 1, true => 0
  | 0, 2, false => 0
  | 0, 2, true => 47856960
  | 1, 0, false => 66920021
  | 1, 0, true => 70427861
  | 1, 1, false => 54788715
  | 1, 1, true => 57108555
  | 1, 2, false => 55662731
  | 1, 2, true => 67058891
  | 2, 0, false => 74909206
  | 2, 0, true => 77414806
  | 2, 1, false => 69358976
  | 2, 1, true => 71432576
  | 2, 2, false => 70031296
  | 2, 2, true => 75405376
  | 3, 0, false => 79669309
  | 3, 0, true => 81673789
  | 3, 1, false => 76324771
  | 3, 1, true => 78113251
  | 3, 2, false => 76838179
  | 3, 2, true => 80276899
  | _, _, _ => 0

def smallReach (s : SmallState) : ℝ := smallNumerator s / 18372252

def smallRoot (t : ℝ) (r : Fin 3) (j : Bool) : ℝ :=
  2/3 + t^2 * (if r = 0 then -2/3 else if r = 1 then 1/3 else 0) +
    t * ((1+t^2*(if r = 2 then 3 else -1))/4) * ((if j then 0 else 1) - 2/3)

def smallSurvival (t : ℝ) (k : Fin 4) : ℝ :=
  (1-t^2)^k.val * (1+t^2)^(3-k.val) / 8

def smallProfile (t : ℝ) (s : SmallState) : ℝ :=
  1 - smallSurvival t s.1 * smallRoot t s.2.1 s.2.2

def smallExcess (t : ℝ) : ℝ :=
  ((1+t^2)^3*(1+t/32+3*t^2/8+3*t^3/32)-1)/11

def slowExcess (t : ℝ) : ℝ := 1-(1-t^2)*(1+t^2)^2

def fastExcess (t : ℝ) : ℝ := t^2

end SweepTracts
