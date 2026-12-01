import Mathlib

/-! Explicit split-coordinate caterpillars, disjoint anchors, the MSC transform,
finite averages, and the two neighbor-joining steps. No graph or score oracle is
assumed. Prefix cuts are exactly the internal edges of the indicated caterpillar. -/
namespace Distique
open Finset
noncomputable section

def taxa (m : ℕ) : Finset ℕ := range (2*m)
def cuts (m : ℕ) : Finset ℕ := range (2*m-3)
def eps (m : ℕ) (t : ℝ) : ℝ := t / (100 * (2*m : ℝ)^2)
def eta (m : ℕ) (t : ℝ) : ℝ := t / (50 * (2*m : ℝ))
def beta : ℝ := Real.log 3
def f (t : ℝ) : ℝ := Real.log (3 - 2 * Real.exp (-t))

def twoLeft (k a b u v : ℕ) : Prop :=
  ((if a ≤ k then 1 else 0) + (if b ≤ k then 1 else 0) +
   (if u ≤ k then 1 else 0) + (if v ≤ k then 1 else 0) : ℕ) = 2
instance (k a b u v : ℕ) : Decidable (twoLeft k a b u v) := by unfold twoLeft; infer_instance

def quartetMatch (a b u v : ℕ) : Prop :=
  max a b < min u v ∨ max u v < min a b
instance (a b u v : ℕ) : Decidable (quartetMatch a b u v) := by unfold quartetMatch; infer_instance

def extraCuts (m a b u v : ℕ) : Finset ℕ :=
  ((cuts m).erase 0).filter fun k => twoLeft (k+1) a b u v

def quartetLength (m : ℕ) (t e : ℝ) (a b u v : ℕ) : ℝ :=
  (if twoLeft 1 a b u v then t else 0) + e * (extraCuts m a b u v).card

def anchorLeft (m i : ℕ) : ℕ := if i = 0 then 0 else if i = 1 then 1 else 2*i-2
def anchorRight (m i : ℕ) : ℕ :=
  if i = 0 then 2*m-2 else if i = 1 then 2*m-1 else 2*i-1

def slot (m a : ℕ) : ℕ :=
  if a = 0 ∨ a = 2*m-2 then 0 else if a = 1 ∨ a = 2*m-1 then 1 else a/2+1

def eligible (m a b : ℕ) : Finset ℕ := ((range m).erase (slot m a)).erase (slot m b)

def mscProbability (matching : Bool) (t : ℝ) : ℝ :=
  if matching then 1 - (2/3 : ℝ) * Real.exp (-t) else Real.exp (-t)/3

def transformed (matching : Bool) (t : ℝ) : ℝ :=
  if matching then beta - f t else beta + t

def raw (m : ℕ) (t e : ℝ) (a b i : ℕ) : ℝ :=
  transformed (decide (quartetMatch a b (anchorLeft m i) (anchorRight m i)))
    (quartetLength m t e a b (anchorLeft m i) (anchorRight m i))

def average (m : ℕ) (t e : ℝ) (a b : ℕ) : ℝ :=
  if a = b then 0 else (∑ i ∈ eligible m a b, raw m t e a b i) / (eligible m a b).card

def nj (S : Finset ℕ) (D : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  ((S.card : ℝ)-2) * D a b - (∑ z ∈ S, D a z) - ∑ z ∈ S, D b z

def IsNJMinimum (S : Finset ℕ) (D : ℕ → ℕ → ℝ) (a b : ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → nj S D a b ≤ nj S D x y

def joinedTaxa (m : ℕ) : Finset ℕ := insert (2*m) (((taxa m).erase 0).erase 1)

def join (m : ℕ) (D : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  if a = b then 0 else if a = 2*m then (D 0 b + D 1 b - D 0 1)/2
  else if b = 2*m then (D 0 a + D 1 a - D 0 1)/2 else D a b

def near (S : Finset ℕ) (D E : ℕ → ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, |D a b - E a b| ≤ r

def wrongSecond (m a b : ℕ) : Prop :=
  (a = 2*m ∧ (b = 2*m-2 ∨ b = 2*m-1)) ∨
  (b = 2*m ∧ (a = 2*m-2 ∨ a = 2*m-1))

def ValidFour (m a b c d : ℕ) : Prop :=
  a<2*m ∧ b<2*m ∧ c<2*m ∧ d<2*m ∧
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

def sideSeparates (C : Finset ℕ) (a b c d : ℕ) : Prop :=
  (a∈C ∧ b∈C ∧ c∉C ∧ d∉C) ∨ (c∈C ∧ d∈C ∧ a∉C ∧ b∉C)

def displays (F : Finset (Finset ℕ)) (a b c d : ℕ) : Prop :=
  ∃ C∈F, sideSeparates C a b c d

def SameQuartets (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ a b c d, ValidFour m a b c d → (displays F a b c d ↔ quartetMatch a b c d)

def prefixSplits (m : ℕ) : Finset (Finset ℕ) := (cuts m).image fun k => range (k+2)

def edgeWeight (t e : ℝ) (k : ℕ) : ℝ := if k=0 then t else e

def prefixLength (m : ℕ) (t e : ℝ) (a b u v : ℕ) : ℝ :=
  ∑ k∈cuts m, if twoLeft (k+1) a b u v then edgeWeight t e k else 0

def wrongSide (j : ℕ) : Finset ℕ := {0,1,j}

def retain (F : Finset (Finset ℕ)) (later : List (Finset ℕ)) : Finset (Finset ℕ) :=
  later.foldl (fun S C => insert C S) F

/-- Finite algebraic block matrix used only as a derived zero-edge limit. -/
def pulse (a b : ℕ) : ℝ := if a = b then 1 else 0

def cherry (a : ℕ) : ℝ := pulse 0 a + pulse 1 a
def mates (m a : ℕ) : ℝ := pulse (2*m-2) a + pulse (2*m-1) a
def ordinary (m a : ℕ) : ℝ := 1 - cherry a - mates m a

def base (m : ℕ) (t g : ℝ) (a b : ℕ) : ℝ :=
  beta * (1 - pulse a b) - g * (pulse 0 a * pulse 1 b + pulse 1 a * pulse 0 b) +
  t / (m-1 : ℝ) * (pulse 0 a * pulse (2*m-2) b + pulse (2*m-2) a * pulse 0 b +
    pulse 1 a * pulse (2*m-1) b + pulse (2*m-1) a * pulse 1 b) +
  t / (m-2 : ℝ) * (cherry a * ordinary m b + ordinary m a * cherry b)

def rowBase (m : ℕ) (t g : ℝ) (a : ℕ) : ℝ :=
  (2*m-1 : ℝ)*beta - g*cherry a + t/(m-1 : ℝ)*(cherry a+mates m a) +
    t/(m-2 : ℝ)*(cherry a*(2*m-4 : ℝ)+2*ordinary m a)

def short (m : ℕ) (t g : ℝ) : ℝ := (beta+g+t/(m-1 : ℝ))/2

def delta (m : ℕ) (t : ℝ) : ℝ := t/(m-2 : ℝ) - t/(2*(m-1 : ℝ))
def gamma (m : ℕ) (t : ℝ) : ℝ := (2*m-6 : ℝ)*delta m t

end
end Distique
