import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace SaturationRadius

abbrev PairFidelity := Fin 6 → ℝ

inductive Split where
  | ab_cd
  | ac_bd
  | ad_bc
  deriving DecidableEq, Fintype

def first (k : Fin 6) : Fin 4 :=
  match k.val with
  | 0 | 1 | 2 => 0
  | 3 | 4 => 1
  | _ => 2

def second (k : Fin 6) : Fin 4 :=
  match k.val with
  | 0 => 1
  | 1 | 3 => 2
  | _ => 3

def side (s : Split) (i : Fin 4) : Bool :=
  match s with
  | .ab_cd => decide (i.val ≤ 1)
  | .ac_bd => decide (i.val = 0 ∨ i.val = 2)
  | .ad_bc => decide (i.val = 0 ∨ i.val = 3)

noncomputable def pairs (s : Split) (a : Fin 4 → ℝ) (b : ℝ) : PairFidelity :=
  fun k =>
    a (first k) * a (second k) * (if side s (first k) = side s (second k) then 1 else b)

/-- Parameter E is exp(minimum internal length); m is exp(-diameter cap). -/
def Model (m E : ℝ) (s : Split) (r : PairFidelity) : Prop :=
  ∃ a b, (∀ i, 0 < a i ∧ a i < 1) ∧ 0 < b ∧ b ≤ 1/E ∧
    r = pairs s a b ∧ ∀ k, m ≤ r k

def ClosedPendantModel (m E : ℝ) (s : Split) (r : PairFidelity) : Prop :=
  ∃ a b, (∀ i, 0 < a i ∧ a i ≤ 1) ∧ 0 < b ∧ b ≤ 1/E ∧
    r = pairs s a b ∧ ∀ k, m ≤ r k

noncomputable def clipped (m : ℝ) (r : PairFidelity) : PairFidelity :=
  fun k => min 1 (max m (r k))

noncomputable def splitProduct (s : Split) (r : PairFidelity) : ℝ :=
  match s with
  | .ab_cd => r 0 * r 5
  | .ac_bd => r 1 * r 4
  | .ad_bc => r 2 * r 3

def Chooses (m : ℝ) (observed : PairFidelity) (s : Split) : Prop :=
  ∀ rival, rival ≠ s → splitProduct rival (clipped m observed) <
    splitProduct s (clipped m observed)

noncomputable def minimumWithinProduct (M e W : ℝ) : ℝ :=
  if W ≤ M*(1+e) then W/(1+e)-e else (W/M-e)*(M-e)

def CubicRoot (E e : ℝ) : Prop :=
  0 < e ∧ E^2 = 1+4*e+4*e^2+e^3

noncomputable def clippedRadius (m E cubic : ℝ) : ℝ :=
  let M := 1/m
  m * (if E^2/(1+cubic) ≤ M then cubic else (E^2-1)/(M+E^2/M+2))

noncomputable def symmetricPairs (m E : ℝ) (s : Split) : PairFidelity :=
  fun k => if side s (first k) = side s (second k) then m*E else m

noncomputable def sign (bit : Bool) : ℝ := if bit then 1 else -1

noncomputable def cfnLaw (r : PairFidelity) (fourth : ℝ) (state : Fin 4 → Bool) : ℝ :=
  (1 + (∑ k : Fin 6, r k * sign (state (first k)) * sign (state (second k))) +
    fourth * (∏ i : Fin 4, sign (state i))) / 16

noncomputable def testingError {n : ℕ} (p q : (Fin 4 → Bool) → ℝ)
    (test : (Fin n → Fin 4 → Bool) → ℝ) : ℝ :=
  ∑ sample : Fin n → Fin 4 → Bool,
    ((∏ t, p (sample t))*test sample + (∏ t, q (sample t))*(1-test sample))

end SaturationRadius
