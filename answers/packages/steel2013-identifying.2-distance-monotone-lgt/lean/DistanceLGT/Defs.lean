import Mathlib

/-! Definitions shared by the paper and the standalone Palomar challenge. -/
namespace DistanceLGT

abbrev Vec (n : ℕ) := Fin n → ℝ

def Box {n : ℕ} (h : Vec n) : Prop := ∀ i, |h i| ≤ 1

def Rates (a b c : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ 2 * a + 4 * b + 6 * c ≤ 1

def pectStep (a b c : ℝ) (h : Vec 5) : Vec 5 :=
  ![(1 - (2*a + 4*b + 3*c))*h 0 + c*(h 4 + h 1 - h 2) + 2*(a-b),
    (1 - (2*a + 2*b + 5*c))*h 1 + c*h 0 + b*(h 3 + h 2) + 2*(a-c),
    (1 - (3*b + 5*c))*h 2 - c*h 0 + b*h 1 + 2*(b-c),
    (1 - (3*b + 5*c))*h 3 + b*h 1 + 2*(b-c),
    (1 - (3*b + 5*c))*h 4 + c*h 0]

def PectCone (h : Vec 5) : Prop :=
  0 ≤ h 0 ∧ 0 ≤ h 2 ∧ 0 ≤ h 4 ∧ 0 ≤ h 1 - h 0 ∧
  0 ≤ h 1 + h 4 - h 2 ∧ h 3 = h 2 + h 4

def pectTerminal (d : ℝ) : Vec 5 := ![1, 1, d, d, 0]

def forkStep (a b c : ℝ) (h : Vec 2) : Vec 2 :=
  ![(1 - (2*a + 6*c))*h 0 - c*h 1 + 2*(a-c),
    (1 - (2*b + 6*c))*h 1 - c*h 0 + 2*(b-c)]

def ForkCone (h : Vec 2) : Prop := 0 ≤ h 0 ∧ h 1 ≤ h 0
def ForkSafe (h : Vec 2) : Prop := ForkCone h ∧ 0 ≤ h 1
def forkTerminal (d : ℝ) : Vec 2 := ![1, d]

noncomputable def probabilitiesFromGaps (g h : ℝ) : Vec 3 :=
  ![(1+g+h)/3, (1-2*g+h)/3, (1+g-2*h)/3]

noncomputable def mix {n : ℕ} (w : ℕ → ℝ) (f : ℕ → Vec n) : Vec n :=
  fun i => ∑' k, w k * f k i

def ProbWeights (w : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ HasSum w 1

noncomputable def poisson (m : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-m) * (m ^ k / (k.factorial : ℝ))

noncomputable def poissonFlow {n : ℕ} (m : ℝ) (step : Vec n → Vec n)
    (h : Vec n) : Vec n :=
  mix (poisson m) (fun k => (step^[k]) h)

structure Epoch where
  x : ℝ
  y : ℝ
  z : ℝ
  duration : ℝ

def Epoch.Valid (e : Epoch) : Prop :=
  0 ≤ e.z ∧ e.z ≤ e.y ∧ e.y ≤ e.x ∧ 0 ≤ e.duration

def Epoch.scale (e : Epoch) : ℝ := 2*e.x + 4*e.y + 6*e.z + 1
def Epoch.mass (e : Epoch) : ℝ := e.scale * e.duration

noncomputable def pectEpoch (e : Epoch) (h : Vec 5) : Vec 5 :=
  poissonFlow e.mass (pectStep (e.x/e.scale) (e.y/e.scale) (e.z/e.scale)) h

noncomputable def forkEpoch (e : Epoch) (h : Vec 2) : Vec 2 :=
  poissonFlow e.mass (forkStep (e.x/e.scale) (e.y/e.scale) (e.z/e.scale)) h

noncomputable def pectRun : List Epoch → Vec 5 → Vec 5
  | [], h => h
  | e :: es, h => pectRun es (pectEpoch e h)

noncomputable def forkRun : List Epoch → Vec 2 → Vec 2
  | [], h => h
  | e :: es, h => forkRun es (forkEpoch e h)

def mass (es : List Epoch) : ℝ := (es.map Epoch.mass).sum

/- Literal three-lineage placements, before the first pair has coalesced. -/
abbrev Placement := Fin 4 × Fin 4 × Fin 4

def distinct (p : Placement) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

def atPos (p : Placement) : Fin 3 → Fin 4 := ![p.1, p.2.1, p.2.2]

def replacePos (p : Placement) (i : Fin 3) (v : Fin 4) : Placement :=
  if i = 0 then (v,p.2.1,p.2.2)
  else if i = 1 then (p.1,v,p.2.2) else (p.1,p.2.1,v)

def pairPayoff (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1 else 0

def jumpValue (h : Placement → ℝ) (p : Placement) (i : Fin 3) (donor : Fin 4) : ℝ :=
  if donor = atPos p i then h p else
  if donor = atPos p 0 then pairPayoff i 0 else
  if donor = atPos p 1 then pairPayoff i 1 else
  if donor = atPos p 2 then pairPayoff i 2 else h (replacePos p i donor)

def pectRate (x y z : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0 else
  if i < 2 ∧ j < 2 then x else
  if i < 3 ∧ j < 3 then y else z

def forkRate (x y z : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0 else
  if i < 2 ∧ j < 2 then x else
  if 2 ≤ i ∧ 2 ≤ j then y else z

def literalDrift (rate : Fin 4 → Fin 4 → ℝ) (h : Placement → ℝ) (p : Placement) : ℝ :=
  ∑ i : Fin 3, ∑ donor : Fin 4,
    rate donor (atPos p i) * (jumpValue h p i donor - h p)

def pectLift (h : Vec 5) (p : Placement) : ℝ :=
  if (p = (0,1,2) ∨ p = (1,0,2)) then h 0 else
  if (p = (0,2,1) ∨ p = (1,2,0)) then -h 0 else
  if (p = (0,1,3) ∨ p = (1,0,3)) then h 1 else
  if (p = (0,3,1) ∨ p = (1,3,0)) then -h 1 else
  if (p = (0,2,3) ∨ p = (1,2,3)) then h 2 else
  if (p = (0,3,2) ∨ p = (1,3,2)) then -h 2 else
  if (p = (2,0,3) ∨ p = (2,1,3)) then h 3 else
  if (p = (2,3,0) ∨ p = (2,3,1)) then -h 3 else
  if (p = (3,0,2) ∨ p = (3,1,2)) then h 4 else
  if (p = (3,2,0) ∨ p = (3,2,1)) then -h 4 else 0

def forkLift (h : Vec 2) : Placement → ℝ :=
  pectLift ![h 0, h 0, 0, -h 1, -h 1]

/- Closed form for one equal-near-rate fork epoch, with cross-rate one. -/
noncomputable def forkLate (c t d : ℝ) : ℝ :=
  (4*(c-1)/(2*c+7) + (1+d-4*(c-1)/(2*c+7))*Real.exp (-(2*c+7)*t)
    - (1-d)*Real.exp (-(2*c+5)*t))/2

noncomputable def forkEarly (c t d : ℝ) : ℝ :=
  (4*(c-1)/(2*c+7) + (1+d-4*(c-1)/(2*c+7))*Real.exp (-(2*c+7)*t)
    + (1-d)*Real.exp (-(2*c+5)*t))/2

noncomputable def forkThreshold (c t : ℝ) : ℝ :=
  (Real.exp (-(2*c+5)*t) - 4*(c-1)/(2*c+7)
    - (1-4*(c-1)/(2*c+7))*Real.exp (-(2*c+7)*t)) /
    (Real.exp (-(2*c+7)*t) + Real.exp (-(2*c+5)*t))

end DistanceLGT
