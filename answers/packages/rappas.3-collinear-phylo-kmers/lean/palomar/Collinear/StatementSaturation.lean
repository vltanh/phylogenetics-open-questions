import Collinear.StatementStatisticalRisk

open scoped NNReal

-- BEGIN SATURATION DEFINITIONS
namespace Collinear.JC
noncomputable section
open scoped Classical

abbrev RefColumn := DNA × DNA × DNA
def refProb (c : RefColumn) : ℚ≥0 := referenceMass c.1 c.2.1 c.2.2
def colPosterior (leaf branch : Bool) (c : RefColumn) (a : DNA) : ℚ≥0 :=
  if branch then posterior leaf c.2.1 c.1 c.2.2 a
  else posterior leaf c.1 c.2.1 c.2.2 a
def unanimous (a : DNA) : RefColumn := (a,a,a)
def unanimousBlock (k : ℕ) (w : Fin k → DNA) : Fin k → RefColumn :=
  fun t => unanimous (w t)

def eventMass {Ω : Type*} [Fintype Ω] (p : Ω → ℚ≥0) (E : Ω → Prop) : ℚ≥0 :=
  ∑ x : Ω, if E x then p x else 0
def iid {Ω : Type*} (p : Ω → ℚ≥0) (N : ℕ) (sample : Fin N → Ω) : ℚ≥0 :=
  ∏ i : Fin N, p (sample i)
def covered {Ω T : Type*} (target : T → Ω) {N : ℕ} (sample : Fin N → Ω) : Prop :=
  ∀ w, ∃ i, sample i = target w

def flatColumn (k N : ℕ) (A : Fin N → Fin k → RefColumn) (j : ℕ) : RefColumn :=
  if hj : j / k < N then
    if ht : j % k < k then A ⟨j/k,hj⟩ ⟨j%k,ht⟩ else unanimous 0
  else unanimous 0
def fullDatabase (branch : Bool) (n k : ℕ) (A : ℕ → RefColumn) (w : Fin k → DNA) : ℚ≥0 :=
  Finset.univ.sup fun leaf : Bool =>
    (Finset.range (n+1-k)).sup fun j =>
      ∏ t : Fin k, colPosterior leaf branch (A (j+t.val)) (w t)
def saturated (k N : ℕ) (A : Fin N → Fin k → RefColumn) : Prop :=
  ∀ branch w, fullDatabase branch (N*k) k (flatColumn k N A) w = (85/106 : ℚ≥0)^k
def failureBound (k N : ℕ) : ℚ≥0 :=
  ((4 : ℕ) : ℚ≥0)^k * (1 - (((53 : ℕ) : ℚ≥0) / ((2048 : ℕ) : ℚ≥0))^k)^N

def conditionalRead (branch : Bool) (k N : ℕ) (A : Fin N → Fin k → RefColumn)
    (q : Fin N → Fin k → DNA) : ℚ≥0 :=
  ∏ b : Fin N, ∏ t : Fin k, colPosterior true branch (A b t) (q b t)
def jointRead (branch : Bool) (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) : ℚ≥0 :=
  iid (iid refProb k) N z.1 * conditionalRead branch k N z.1 z.2

def siteP (c : RefColumn) (a : DNA) : ℚ≥0 := refProb c * colPosterior true false c a
def siteQ (c : RefColumn) (a : DNA) : ℚ≥0 := refProb c * colPosterior true true c a
def siteEnvelope (c : RefColumn) (a : DNA) : ℚ≥0 :=
  if c = (0,1,0) ∨ c = (1,0,0) then refProb c * budget a
  else (siteP c a + siteQ c a) / 2
def sampleEnvelope (k N : ℕ)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) : ℚ≥0 :=
  ∏ b : Fin N, ∏ t : Fin k, siteEnvelope (z.1 b t) (z.2 b t)

end
end Collinear.JC
-- END SATURATION DEFINITIONS
