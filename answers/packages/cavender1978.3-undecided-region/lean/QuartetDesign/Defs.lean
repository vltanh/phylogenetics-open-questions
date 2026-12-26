import Mathlib

set_option autoImplicit false

namespace QuartetDesign

abbrev Params := Fin 5 → ℝ
abbrev Outcome := Fin 4

def Valid (p : Params) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2

def mix (t x y : ℝ) : ℝ := (1 - t) * x + t * y

def interp1 (a : ℝ) (f : Bool → ℝ) : ℝ := mix a (f false) (f true)
def interp2 (a b : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  mix a (interp1 b (f false)) (interp1 b (f true))
def interp3 (a b c : ℝ) (f : Bool → Bool → Bool → ℝ) : ℝ :=
  mix a (interp2 b c (f false)) (interp2 b c (f true))
def interp4 (a b c d : ℝ) (f : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  mix a (interp3 b c d (f false)) (interp3 b c d (f true))
def interp5 (a b c d e : ℝ) (f : Bool → Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  mix a (interp4 b c d e (f false)) (interp4 b c d e (f true))

/-- Complement-invariant parsimony observation on topology 12|34.
    The first four bits are pendant flips and the fifth is the internal flip. -/
def observe (a b c d e : Bool) : Outcome :=
  let u := Bool.xor c e
  let v := Bool.xor d e
  if a = b ∧ u = v ∧ a ≠ u then 1
  else if a = u ∧ b = v ∧ a ≠ b then 2
  else if a = v ∧ b = u ∧ a ≠ b then 3
  else 0

def raw (p : Params) (f : Outcome → ℝ) : ℝ :=
  interp5 (p 0) (p 1) (p 2) (p 3) (p 4)
    (fun a b c d e => f (observe a b c d e))

def fidelity (p : Params) (i : Fin 5) : ℝ := 1 - 2 * p i

noncomputable def prob1 (p : Params) : ℝ :=
  let a := fidelity p 0; let b := fidelity p 1
  let c := fidelity p 2; let d := fidelity p 3; let e := fidelity p 4
  (1 + a*b + c*d - e*(a*c+a*d+b*c+b*d) + a*b*c*d) / 8

noncomputable def prob2 (p : Params) : ℝ :=
  let a := fidelity p 0; let b := fidelity p 1
  let c := fidelity p 2; let d := fidelity p 3; let e := fidelity p 4
  (1 - a*b - c*d + e*(a*c-a*d-b*c+b*d) + a*b*c*d) / 8

noncomputable def prob3 (p : Params) : ℝ :=
  let a := fidelity p 0; let b := fidelity p 1
  let c := fidelity p 2; let d := fidelity p 3; let e := fidelity p 4
  (1 - a*b - c*d + e*(-a*c+a*d+b*c-b*d) + a*b*c*d) / 8

noncomputable def prob0 (p : Params) : ℝ := 1 - prob1 p - prob2 p - prob3 p

noncomputable def expected (p : Params) (f : Outcome → ℝ) : ℝ :=
  prob0 p * f 0 + prob1 p * f 1 + prob2 p * f 2 + prob3 p * f 3

noncomputable def corner (a b c d e : Bool) : Params :=
  ![if a then 1/2 else 0, if b then 1/2 else 0,
    if c then 1/2 else 0, if d then 1/2 else 0, if e then 1/2 else 0]

noncomputable def cornerValue (f : Outcome → ℝ) (a b c d e : Bool) : ℝ :=
  expected (corner a b c d e) f

noncomputable def weightedDistance (p q : Params) : ℝ :=
  (|p 0-q 0| + |p 1-q 1| + |p 2-q 2| + |p 3-q 3|)/2 + |p 4-q 4|

def Close (p q : Params) (h : ℝ) : Prop := ∀ i, |p i-q i| ≤ h

/-- Expectation of a terminal payoff for N independent columns. -/
noncomputable def sample : ℕ → Params → (List Outcome → ℝ) → ℝ
  | 0, _, f => f []
  | n+1, p, f => expected p (fun a => sample n p (fun xs => f (a::xs)))

def twoSiteEvent (xs : List Outcome) : ℝ :=
  match xs with
  | [a,b] => if a ≠ 0 ∧ b ≠ 0 ∧ (a = 2 ∨ b = 2) then 1 else 0
  | _ => 0

noncomputable def eventRisk (p : Params) : ℝ :=
  prob2 p ^ 2 + 2 * prob2 p * (prob1 p + prob3 p)

noncomputable def witness : Params := ![0, 1/2, 0, 1/2, 1/3]
noncomputable def nearCorner (h : ℝ) : Params := ![h,h,h,h,1/2-h]
noncomputable def sharpCorner : Params := ![0,0,0,0,1/2]

def Grid (m : ℕ) (p : Params) : Prop :=
  ∀ i, ∃ k : ℤ, 0 ≤ k ∧ k ≤ (m : ℤ) ∧ p i = (k : ℝ)/(2*(m : ℝ))

noncomputable def rounded (m : ℕ) (p : Params) : Params :=
  fun i => (round (2*(m : ℝ)*p i) : ℝ)/(2*(m : ℝ))

noncomputable def delta (n m : ℕ) : ℝ := 3*(n : ℝ)/(4*(m : ℝ))

def decisionMass (q : Fin 3 → ℝ) : ℝ := q 0 + q 1 + q 2
def wrong (q : Fin 3 → ℝ) (i : Fin 3) : ℝ := decisionMass q - q i

def RuleValid {S : Type} (q : S → Fin 3 → ℝ) : Prop :=
  ∀ s, (∀ i, 0 ≤ q s i) ∧ decisionMass (q s) ≤ 1

def scaled {S : Type} (t : ℝ) (q : S → Fin 3 → ℝ) : S → Fin 3 → ℝ :=
  fun s i => t * q s i

def abstention {S : Type} [Fintype S] (w : S → ℝ) (q : S → Fin 3 → ℝ) : ℝ :=
  ∑ s, w s * (1 - decisionMass (q s))

noncomputable def risk {S : Type} (n : ℕ) (encode : List Outcome → S)
    (q : S → Fin 3 → ℝ) (i : Fin 3) (p : Params) : ℝ :=
  sample n p (fun xs => wrong (q (encode xs)) i)

/-- Move the base informative outcome 1 to the true topology's label i+1. -/
def relabel (i : Fin 3) (a : Outcome) : Outcome :=
  if i = 0 then a
  else if i = 1 then (if a = 1 then 2 else if a = 2 then 1 else a)
  else (if a = 1 then 3 else if a = 3 then 1 else a)

noncomputable def topologyRisk {S : Type} (n : ℕ) (encode : List Outcome → S)
    (q : S → Fin 3 → ℝ) (i : Fin 3) (p : Params) : ℝ :=
  risk n (fun xs => encode (xs.map (relabel i))) q i p

noncomputable def constantRule {S : Type} (a : ℝ) : S → Fin 3 → ℝ := fun _ _ => a/2

end QuartetDesign
