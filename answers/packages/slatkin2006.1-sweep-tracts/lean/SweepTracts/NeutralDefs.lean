module

public import SweepTracts.MosaicDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def uniformCell (A : Type*) [Fintype A] : ℝ := 1 / Fintype.card A

def together (i j : I) (x : I → A) : ℝ := if x i = x j then 1 else 0

def pairContrast (i j : I) (x : I → A) : ℝ := together i j x - uniformCell A

def retained (w : I → A → ℝ) (d : ℝ) (x : I → A) (i : I) (a : A) : ℝ :=
  (if x i = a then Real.exp (-d) else 0) + (1-Real.exp (-d)) * w i a

/-- A mean over the joint law at distance d. -/
def jointMean (w : I → A → ℝ) (d : ℝ) (f : (I → A) → (I → A) → ℝ) : ℝ :=
  mean (productLaw w) (fun x => future w (f x) d x)

def edgeHit (i j k l : I) (x y : I → A) : ℝ :=
  if x i = y k ∧ x j = y l then 1 else 0

def agreement (i j k l : I) (x y : I → A) : ℝ :=
  if (x i = y k ∧ x j = y l) ∨ (x i = y l ∧ x j = y k) then 1 else 0

/-- Discordance change from its conditional expectation of two thirds.
An unresolved triple has conditional expectation two thirds.
A triple collision uses the Boolean priority mark (true for discordance). -/
def tripletChange (a b c : A) (tie : Bool) : ℝ :=
  if a = b then
    if b = c then (if tie then 1 else 0) - 2/3 else -2/3
  else if a = c ∨ b = c then 1/3 else 0

def overlap (E F : Finset (I × I)) : ℝ :=
  ∑ e ∈ E, ∑ f ∈ F, if (e.1 = f.1 ∧ e.2 = f.2) ∨ (e.1 = f.2 ∧ e.2 = f.1) then 1 else 0

def legal (w : I → A → ℝ) (E : Finset (I × I)) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2 ∧ (∀ a, w e.1 a = uniformCell A) ∧ (∀ a, w e.2 a = uniformCell A)

def signal (E : Finset (I × I)) (u : I × I → ℝ) (x : I → A) : ℝ :=
  ∑ e ∈ E, u e * pairContrast e.1 e.2 x

def continued (E F : Finset (I × I)) (x y : I → A) : ℝ :=
  ∑ e ∈ E, ∑ f ∈ F, agreement e.1 e.2 f.1 f.2 x y

end SweepTracts
