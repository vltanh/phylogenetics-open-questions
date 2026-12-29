import Mathlib

set_option autoImplicit false

namespace TauCone

/-- Refinement of actual finite-label equivalence relations. -/
def Refines {α : Type*} (P Q : Setoid α) : Prop :=
  ∀ x y, P.r x y → Q.r x y

def ChainMonotone {α : Type*} (H : ℕ → Setoid α) : Prop :=
  ∀ i j, i ≤ j → Refines (H i) (H j)

def Compatible {α : Type*} (P Q : Setoid α) : Prop :=
  Refines P Q ∨ Refines Q P

def axes (n : ℕ) : Finset ℕ := Finset.Icc 1 (n - 2)

def peripheral (n k : ℕ) : Finset ℕ :=
  Finset.Icc 1 (k - 1) ∪ Finset.Icc (n - k + 1) (n - 2)

def Good {α : Type*} (n k : ℕ) (A B : ℕ → Setoid α) : Prop :=
  ¬ Refines (A 1) (B (n-k)) ∧ ¬ Refines (B 1) (A (n-k)) ∧
  ¬ Refines (B k) (A (n-2)) ∧ ¬ Refines (A k) (B (n-2))

noncomputable def mass (p : ℕ → ℝ) (I : Finset ℕ) : ℝ := ∑ i ∈ I, p i

def Normalized (n : ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ mass p (axes n) = 1

/-- The exact one-block Owen--Provan independent-set test, not the geometric
metric as a new definition. The paper identifies this test with cone status
using the cited published extension criterion. -/
def ConeTest {α : Type*} (n : ℕ) (A B : ℕ → Setoid α)
    (p q : ℕ → ℝ) : Prop :=
  ∀ C D : Finset ℕ, C ⊆ axes n → D ⊆ axes n →
    (∀ i ∈ C, ∀ j ∈ D, Compatible (A i) (B j)) → mass p C + mass q D ≤ 1

noncomputable def flag (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

noncomputable def failure {α : Type*} (n : ℕ) (A B : ℕ → Setoid α)
    (p q : ℕ → ℝ) : ℝ := flag (¬ ConeTest n A B p q)

noncomputable def badCount {α : Type*} (n k : ℕ) (A B : ℕ → Setoid α) : ℝ :=
  flag (Refines (A 1) (B (n-k))) + flag (Refines (B 1) (A (n-k))) +
  flag (Refines (B k) (A (n-2))) + flag (Refines (A k) (B (n-2)))

noncomputable def phi (a : ℕ) (u : ℝ) : ℝ := u ^ a + (1-u) ^ a

/-- Block sizes are `e+1`; their total excess over singletons is `es.sum`. -/
noncomputable def blockProduct : List ℕ → ℝ → ℝ
  | [], _ => 1
  | e :: es, u => phi (e+1) u * blockProduct es u

/-- Exact root-cut law as the beta-binomial colouring integral conditioned
on both colours occurring. Its identification with the standard uniform-history
root split is proved by history counting in the manuscript. -/
noncomputable def rootCutProbability (n : ℕ) (es : List ℕ) : ℝ :=
  ((∫ u in (0:ℝ)..1, blockProduct es u) - 2 / ((n:ℝ)+1)) /
    (((n:ℝ)-1) / ((n:ℝ)+1))

noncomputable def cherryBound (n k : ℕ) : ℝ :=
  2 * ((n:ℝ)-(k:ℝ)) / (((k:ℝ)+1)*((n:ℝ)-1))

noncomputable def cutBound (n k : ℕ) : ℝ :=
  2 * ((n:ℝ)-(k:ℝ)-1) / (((k:ℝ)+2)*((n:ℝ)-1))

/-- Survival from `k+t` lineages down to `k` under pairwise uniform mergers. -/
noncomputable def survival (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | t+1 => survival k t *
      (1 - 2 / (((k:ℝ)+(t:ℝ)+1)*((k:ℝ)+(t:ℝ))))

noncomputable def finiteBound (n k : ℕ) : ℝ :=
  2 * cherryBound n k + 2 * cutBound n k +
    (4*(k:ℝ)-6)/((n:ℝ)-2)

/-- Normalized squared lengths when `u i` denotes the squared raw length. -/
noncomputable def normalizedMasses (n : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  u i / mass u (axes n)

/-- Outside-minus-inside squared mass, written without a complementary sum. -/
noncomputable def signedMass (n k : ℕ) (u : ℕ → ℝ) : ℝ :=
  mass u (axes n) - 2 * mass u (peripheral n k)

noncomputable def cubeMean (n k : ℕ) : ℝ := ((n:ℝ)+4-4*(k:ℝ))/3
noncomputable def cubeVariance (n : ℕ) : ℝ := 4*((n:ℝ)-2)/45
noncomputable def cubeBound (n k : ℕ) : ℝ :=
  2*cherryBound n k + 2*cutBound n k +
    8*((n:ℝ)-2)/(5*((n:ℝ)+4-4*(k:ℝ))^2)

end TauCone
