module
public import Mathlib
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

abbrev Base := Fin 4
abbrev Vec := Base → ℝ

def Prob (p : Vec) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def mix (a : ℝ) (p q : Vec) : Vec := fun j => a * p j + (1-a) * q j

def rowK (a : ℝ) (q : Vec) (i : Base) : Vec := mix a (fun j => if i = j then 1 else 0) q

def joint (p : Vec) (P Q : Base → Vec) (i j : Base) :=
  ∑ x, p x * P x i * Q x j

def noise (a : ℝ) (p m : Vec) : Vec := fun i => (m i - a*p i)/(1-a)

def dot (p q : Vec) := ∑ i, p i * q i

def total (u : Vec) := ∑ i, u i

def assocMass (u : Vec) := total u ^ 2 - dot u u

def Fits (h r : ℝ) (p H R M : Vec) : Prop :=
  ∃ x y z, Prob x ∧ Prob y ∧ Prob z ∧
    mix h p x = H ∧ mix r p y = R ∧ mix r p z = M

def bounds (k : ℝ) (H R M : Vec) : Vec :=
  fun i => min (H i / k) (min (R i) (M i))

def lowerVec (m t : ℝ) : Vec := ![m,t,t,t]
def upperVec (c : Vec) (z : ℝ) : Vec := ![z,c 1,c 2,c 3]

def age (T k r : ℝ) := T * (Real.log r / Real.log (k*r))

def residual (p q : Vec) (eq : ℝ) := eq - dot p q

def moments (H R M : Vec) (rm hm hr : ℝ) : ℝ × ℝ :=
  ((residual H M hm + residual H R hr)/2, residual R M rm)

def average (H R M : Vec) : Vec := fun i => (H i + R i + M i)/3

def albH : Vec := ![175/608,118/608,118/608,197/608]
def albR : Vec := ![118/608,187/608,165/608,138/608]
def albM : Vec := ![126/608,164/608,150/608,168/608]
def afpH : Vec := ![170/605,120/605,111/605,204/605]
def afpR : Vec := ![127/605,181/605,153/605,144/605]
def afpM : Vec := ![135/605,168/605,159/605,143/605]

def witness (k B r : ℝ) (H R M : Vec) :=
  ∃ p, Prob p ∧ Fits (k*r) r p H R M ∧ r^2 * (1-dot p p) = B

def encloses (k B : ℝ) (H R M : Vec) (a b d e : ℝ) :=
  ∀ r : ℝ, 0 < r → r < 1 →
    (witness k B r H R M → a ≤ r ∧ r ≤ e) ∧
    (b ≤ r ∧ r ≤ d → witness k B r H R M)

def diffTerm (a b : ℝ) := (a-b)^2/(a+b)

def bowker (T : Base → Vec) := diffTerm (T 0 1) (T 1 0) + diffTerm (T 0 2) (T 2 0) +
  diffTerm (T 0 3) (T 3 0) + diffTerm (T 1 2) (T 2 1) +
  diffTerm (T 1 3) (T 3 1) + diffTerm (T 2 3) (T 3 2)

def bovine : Base → Vec :=
  ![![463,91,96,28], ![86,140,100,5], ![120,164,227,6], ![49,14,8,4]]

def human : Base → Vec :=
  ![![386,74,193,65], ![83,104,216,6], ![76,81,265,9], ![24,3,12,4]]

end ResetClock
