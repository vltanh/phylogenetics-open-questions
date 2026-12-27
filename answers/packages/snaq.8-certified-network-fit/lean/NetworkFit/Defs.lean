import Mathlib

/-! Finite probability, marginal evidence, and model-profile definitions.
The Challenge copies this block verbatim and imports no project theorem. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace NetworkFit

open scoped BigOperators

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

def mean {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.mass x * f x

noncomputable def eventMass {Ω : Type} [Fintype Ω] (μ : Law Ω)
    (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if A x then μ.mass x else 0

noncomputable def marginal {Ω Y : Type} [Fintype Ω] [DecidableEq Y]
    (μ : Law Ω) (g : Ω → Y) (y : Y) : ℝ :=
  ∑ x, if g x = y then μ.mass x else 0

def evidence {Ω Q : Type} [Fintype Q] (Y : Q → Type)
    (g : (q : Q) → Ω → Y q) (w : Q → ℝ)
    (a p : (q : Q) → Y q → ℝ) (x : Ω) : ℝ :=
  ∑ q, w q * (a q (g q x) / p q (g q x))

noncomputable def profile {Ω Θ : Type} (H : Set Θ)
    (E : Θ → Ω → ℝ) (x : Ω) : ℝ :=
  sInf ((fun θ => E θ x) '' H)

/-- A rejection lower bound must be below every null score, not above a fitted score. -/
def LowerCertificate {Ω Θ : Type} (H : Set Θ)
    (E : Θ → Ω → ℝ) (C : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ C x) ∧ ∀ θ ∈ H, ∀ x, C x ≤ E θ x

/-- No nonrejected model of size at most h0 was found by exhaustive nested testing. -/
def Overstates {Ω : Type} (C : ℕ → Ω → ℝ) (threshold : ℝ)
    (h0 : ℕ) (x : Ω) : Prop :=
  ∀ h ≤ h0, threshold ≤ C h x

/-- Fixed-length words represented recursively, avoiding any infinite probability space. -/
def Word (A : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => A × Word A n

instance wordFintype (A : Type) [Fintype A] : (n : ℕ) → Fintype (Word A n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
      letI := wordFintype A n
      exact inferInstanceAs (Fintype (A × Word A n))

instance wordDecidableEq (A : Type) [DecidableEq A] : (n : ℕ) → DecidableEq (Word A n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => by
      letI := wordDecidableEq A n
      exact inferInstanceAs (DecidableEq (A × Word A n))

def iid {A : Type} (p : A → ℝ) : (n : ℕ) → Word A n → ℝ
  | 0, _ => 1
  | n + 1, x => p x.1 * iid p n x.2

def mapWord {A B : Type} (g : A → B) : (n : ℕ) → Word A n → Word B n
  | 0, _ => ()
  | n + 1, x => (g x.1, mapWord g n x.2)

abbrev Counts := ℕ × ℕ × ℕ

def countTotal (c : Counts) : ℕ := c.1 + c.2.1 + c.2.2

def increment (c : Counts) (j : Fin 3) : Counts :=
  if j = 0 then (c.1 + 1, c.2.1, c.2.2)
  else if j = 1 then (c.1, c.2.1 + 1, c.2.2)
  else (c.1, c.2.1, c.2.2 + 1)

def predictive (c : Counts) (j : Fin 3) : ℝ :=
  (if j = 0 then (c.1 : ℝ) + 1
   else if j = 1 then (c.2.1 : ℝ) + 1
   else (c.2.2 : ℝ) + 1) / ((countTotal c : ℝ) + 3)

def polya (c : Counts) : (n : ℕ) → Word (Fin 3) n → ℝ
  | 0, _ => 1
  | n + 1, x => predictive c x.1 * polya (increment c x.1) n x.2

def finalCounts (c : Counts) : (n : ℕ) → Word (Fin 3) n → Counts
  | 0, _ => c
  | n + 1, x => finalCounts (increment c x.1) n x.2

def dirichletMass (c : Counts) : ℝ :=
  2 * (c.1.factorial : ℝ) * (c.2.1.factorial : ℝ) * (c.2.2.factorial : ℝ) /
    ((countTotal c + 2).factorial : ℝ)

def rayLikelihood (k l : ℕ) (s : ℝ) : ℝ :=
  s ^ k * ((1 - s) / 2) ^ l

def rayFit (k l : ℕ) : ℝ :=
  max (1 / 3 : ℝ) ((k : ℝ) / ((k : ℝ) + (l : ℝ)))

def rayEnvelope (k l : ℕ) : ℝ := rayLikelihood k l (rayFit k l)

def quartetLikelihood (c : Counts) (p : Fin 3 → ℝ) : ℝ :=
  p 0 ^ c.1 * p 1 ^ c.2.1 * p 2 ^ c.2.2

def treeRay (j : Fin 3) (s : ℝ) (i : Fin 3) : ℝ :=
  if i = j then s else (1 - s) / 2

def treeEnvelope (c : Counts) : ℝ :=
  max (rayEnvelope c.1 (c.2.1 + c.2.2))
    (max (rayEnvelope c.2.1 (c.1 + c.2.2))
      (rayEnvelope c.2.2 (c.1 + c.2.1)))

def productFailure (r : ℝ) : ℝ := 1 / r

/-- The first category is the nondisplayed quartet of a prescribed four-cycle. -/
def CycleWedge (p : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 = 1 ∧ p 0 ≤ p 1 ∧ p 0 ≤ p 2

def CycleInterior (p : Fin 3 → ℝ) : Prop :=
  0 < p 0 ∧ p 0 < p 1 ∧ p 0 < p 2 ∧ p 0 + p 1 + p 2 = 1

def StochasticCycle (g x y : ℝ) : Prop :=
  0 < g ∧ g < 1 ∧ 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1

/-- Published four-cycle CF map, written using its two positive contrasts. -/
def cycleCF (g x y : ℝ) : Fin 3 → ℝ :=
  let a := (1-g)*(1-x)
  let b := g*(1-y)
  let q := (1-a-b)/3
  ![q, q+a, q+b]

/-- Counts are ordered with b ≤ c only for the formula; category 0 stays fixed. -/
def cycleFit (a b c : ℕ) : Fin 3 → ℝ :=
  let n : ℝ := (a : ℝ)+(b : ℝ)+(c : ℝ)
  if a+b+c=0 then ![1/3, 1/3, 1/3]
  else if a ≤ b then ![(a : ℝ)/n, (b : ℝ)/n, (c : ℝ)/n]
  else if a+b ≤ 2*c then
    ![((a : ℝ)+(b : ℝ))/(2*n), ((a : ℝ)+(b : ℝ))/(2*n), (c : ℝ)/n]
  else ![1/3, 1/3, 1/3]

def cycleEnvelope (a b c : ℕ) : ℝ :=
  quartetLikelihood (a,b,c) (cycleFit a b c)

def cyclePerturb (p : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i => (1-t)*p i + t*(![(1/6 : ℝ), 5/12, 5/12] i)

end NetworkFit

end
-- END SHARED DEFINITIONS
