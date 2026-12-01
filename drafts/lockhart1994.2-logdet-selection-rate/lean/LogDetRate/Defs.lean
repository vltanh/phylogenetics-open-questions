module
public import Mathlib

@[expose] public noncomputable section
namespace LogDetRate
open scoped BigOperators

variable {E : Type} [Fintype E]
def score (c x : E → ℝ) : ℝ := ∑ e, c e * x e
def size (c : E → ℝ) : ℝ := ∑ e, |c e|

/-- The current NJ distances are linear forms in the original unordered pair distances. -/
def njScore {V : Type} [Fintype V] (d : V → V → E → ℝ) (i j : V) (e : E) : ℝ :=
  (Fintype.card V - 2 : ℝ) * d i j e - ∑ k, d i k e - ∑ k, d j k e
def reduced {V : Type} (d : V → V → E → ℝ) (i j k : V) (e : E) : ℝ :=
  (d i k e + d j k e - d i j e)/2

/-- Each guard is a competitor score minus the score of the chosen pair.
Identical forms are removed after retaining their first representative. -/
def follows {S : Type} (c : S → E → ℝ) (x : E → ℝ) : Prop := ∀ s, 0 < score (c s) x

def rawLogDet (z : ℝ) : ℝ := -Real.log z

def typeMass {A : Type} [Fintype A] (p : A → ℝ) (c : A → ℕ) : ℝ :=
  Nat.multinomial Finset.univ c * ∏ i, (p i)^(c i)
def empirical {A : Type} (n : ℕ) (c : A → ℕ) (i : A) : ℝ := (c i : ℝ) / n
def typeRatio {A : Type} [Fintype A] (p : A → ℝ) (n : ℕ) (c : A → ℕ) : ℝ :=
  ∏ i, (p i / empirical n c i)^(c i)

def joint {A : Type} [Fintype A] {k : ℕ} (x y : A → Fin k) (p : A → ℝ) :
    Matrix (Fin k) (Fin k) ℝ := fun i j => ∑ a, if x a = i ∧ y a = j then p a else 0

def adjusted (n k : ℕ) (z : ℝ) : ℝ := (n : ℝ)^k / (n.descFactorial k : ℝ) * z

def signedKernel {k : ℕ} (x y : Fin k → Fin k) : ℝ :=
  (Matrix.of (fun a b => if x b = a then (1 : ℝ) else 0)).det *
  (Matrix.of (fun a b => if y b = a then (1 : ℝ) else 0)).det

def sampleTable {n k : ℕ} (x y : Fin n → Fin k) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => (∑ s, if x s = a ∧ y s = b then (1 : ℝ) else 0) / n

def injectiveAverage (n k : ℕ) (f : (Fin k → Fin n) → ℝ) : ℝ :=
  (∑ e : Fin k ↪ Fin n, f e) / (n.descFactorial k : ℝ)

def massOf {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (p : A → ℝ)
    (event : (A → ℕ) → Prop) : ℝ := by
  classical
  exact ∑ c ∈ (Finset.piAntidiag Finset.univ n).filter event, typeMass p c

abbrev Quartet := Fin 2 × Fin 2 × Fin 2 × Fin 2
def coord (i : Fin 4) (v : Quartet) : Fin 2 := ![v.1,v.2.1,v.2.2.1,v.2.2.2] i
def baseline (b : ℝ) (v : Quartet) : ℝ := (1-b)/16 +
  (if v.1=v.2.1 ∧ v.2.1=v.2.2.1 ∧ v.2.2.1=v.2.2.2 then b/2 else 0)
def sameSide (swap : Bool) (i j : Fin 4) : Bool :=
  if swap then (i.val%2 == j.val%2) else (i.val/2 == j.val/2)
def quartetLaw (swap : Bool) (b η : ℝ) (v : Quartet) : ℝ :=
  (1-η)*baseline b v + η*(if swap then
    (if v.1=v.2.2.1 ∧ v.2.1=v.2.2.2 then 1/4 else 0)
    else (if v.1=v.2.1 ∧ v.2.2.1=v.2.2.2 then 1/4 else 0))

end LogDetRate
