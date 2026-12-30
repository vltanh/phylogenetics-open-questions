module

public import Mathlib

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance

abbrev Law (m : ℕ) := Fin m → ℚ
abbrev Counts (m : ℕ) := Fin m → ℕ
abbrev Likelihood (m : ℕ) := Fin m → ℚ

def IsLaw {m : ℕ} (p : Law m) : Prop :=
  (∀ g, 0 ≤ p g) ∧ ∑ g, p g = 1

def mix {m : ℕ} (eps : ℚ) (p h : Law m) : Law m :=
  fun g => (1 - eps) * p g + eps * h g

def Fits {m : ℕ} (eps : ℚ) (p r : Law m) : Prop :=
  ∃ h : Law m, IsLaw h ∧ r = mix eps p h

def tv {m : ℕ} (p q : Law m) : ℚ :=
  (∑ g, |p g - q g|) / 2

def favored {m : ℕ} (p q : Law m) : Finset (Fin m) :=
  Finset.univ.filter fun g => q g < p g

def eventMass {m : ℕ} (p : Law m) (A : Finset (Fin m)) : ℚ :=
  ∑ g ∈ A, p g

def tripleLaw (i : Fin 3) (survival : ℚ) : Law 3 :=
  fun j => if j = i then 1 - 2 * survival / 3 else survival / 3

def total {m : ℕ} (d : Counts m) : ℕ := ∑ g, d g

def decAt {m : ℕ} (d : Counts m) (g : Fin m) : Counts m :=
  fun t => if t = g then d t - 1 else d t

def cleanFactor {m : ℕ} (p : Law m) (eps : ℚ) (l : Likelihood m) : ℚ :=
  (1 - eps) * ∑ g, p g * l g

def coefficients {m : ℕ} (p : Law m) (eps : ℚ) :
    List (Likelihood m) → Counts m → ℚ
  | [], d => if total d = 0 then 1 else 0
  | l :: ls, d =>
    cleanFactor p eps l * coefficients p eps ls d +
      ∑ g, if 0 < d g then eps * l g * coefficients p eps ls (decAt d g)
        else 0

def countFlags {m n : ℕ} (z : Fin n → Option (Fin m)) : Counts m :=
  fun g => (Finset.univ.filter fun i => z i = some g).card

def flagFactor {m : ℕ} (p : Law m) (eps : ℚ) (l : Likelihood m)
    (flag : Option (Fin m)) : ℚ :=
  match flag with
  | none => cleanFactor p eps l
  | some g => eps * l g

def explicitWeight {m : ℕ} (p : Law m) (eps : ℚ) (ls : List (Likelihood m))
    (z : Fin ls.length → Option (Fin m)) : ℚ :=
  ∏ i, flagFactor p eps (ls.get i) (z i)

def rising (a j : ℕ) : ℚ :=
  ∏ r ∈ Finset.range j, (a + r : ℕ)

def dirichletMoment {m : ℕ} (alpha d : Counts m) : ℚ :=
  (∏ g, rising (alpha g) (d g)) / rising (total alpha) (total d)

def valueCounts {m n : ℕ} (d : Fin m → Fin (n + 1)) : Counts m :=
  fun g => (d g).val

def boundedEvidence {m : ℕ} (p : Law m) (eps : ℚ) (ls : List (Likelihood m))
    (alpha : Counts m) (b : ℕ) : ℚ :=
  ∑ q : Fin m → Fin (ls.length + 1),
    if total (valueCounts q) ≤ b then
      coefficients p eps ls (valueCounts q) * dirichletMoment alpha (valueCounts q)
    else 0

def binomialTail (n b : ℕ) (eps : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    if b < j then (n.choose j : ℚ) * eps ^ j * (1 - eps) ^ (n - j) else 0

end RareDiscordance
