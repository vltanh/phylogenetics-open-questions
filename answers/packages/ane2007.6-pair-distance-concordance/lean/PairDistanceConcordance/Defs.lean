import Mathlib

open scoped BigOperators

namespace PairDistanceConcordance

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {g : ℕ}

abbrev Cohort (T : Type) (g : ℕ) := Fin g → T
abbrev Counts (T : Type) [Fintype T] (g : ℕ) :=
  {n : T → Fin (g+1) // (∑ t : T, (n t).val) = g}

def mass {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a : A, p a = 1

def exchangeable (P : Cohort T g → ℝ) : Prop :=
  ∀ z (σ : Equiv.Perm (Fin g)), P (z ∘ σ) = P z

def marginal (P : Cohort T g → ℝ) (hg : 2 ≤ g) (t : T) : ℝ :=
  ∑ z : Cohort T g, if z ⟨0, by omega⟩ = t then P z else 0

def distanceLaw (d : T → T → ℕ) (P : Cohort T g → ℝ) (hg : 2 ≤ g) (r : ℕ) : ℝ :=
  ∑ z : Cohort T g, if d (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) = r then P z else 0

def iidDistance (d : T → T → ℕ) (p : T → ℝ) (r : ℕ) : ℝ :=
  ∑ t : T, ∑ u : T, if d t u = r then p t * p u else 0

def historicalFreq (n : Counts T g) (t : T) : ℝ := ((n.val t).val : ℝ) / (g : ℝ)

def withoutReplacement (d : T → T → ℕ) (n : Counts T g) (r : ℕ) : ℝ :=
  (∑ t : T, ∑ u : T, if d t u = r then
    ((n.val t).val : ℝ) * (((n.val u).val : ℝ) - (if t = u then 1 else 0)) else 0) /
    ((g : ℝ) * ((g : ℝ)-1))

def attainable (d : T → T → ℕ) (g : ℕ) (hg : 2 ≤ g) (π : T → ℝ) (h : ℕ → ℝ) : Prop :=
  ∃ P : Cohort T g → ℝ, mass P ∧ exchangeable P ∧ marginal P hg = π ∧ distanceLaw d P hg = h

def clique (A : T → T → Prop) (C : Finset T) : Prop :=
  ∀ t ∈ C, ∀ u ∈ C, t ≠ u → A t u

def edgeMass (A : T → T → Prop) (p : T → ℝ) : ℝ := by
  classical
  exact ∑ t : T, ∑ u : T, if A t u then p t * p u else 0

def finiteEdgeMass (A : T → T → Prop) (n : Counts T g) : ℝ := by
  classical
  exact (∑ t : T, ∑ u : T, if A t u then ((n.val t).val : ℝ) * ((n.val u).val : ℝ)
      else 0) / ((g : ℝ) * ((g : ℝ)-1))

def finiteBound (g k : ℕ) : ℝ :=
  let q : ℝ := ((g / k : ℕ) : ℝ)
  let r : ℝ := ((g % k : ℕ) : ℝ)
  1 - (((k : ℝ)-r)*q*(q-1) + r*(q+1)*q) / ((g : ℝ)*((g : ℝ)-1))

def halfRF {S : Type} [DecidableEq S] (A B : Finset S) : ℕ := (A \ B).card

structure SplitFamily (S : Type) [DecidableEq S] where
  trees : Finset (Finset S)
  rank : ℕ
  compat : S → S → Prop
  symm : Symmetric compat
  fixedRank : ∀ A ∈ trees, A.card = rank
  valid : ∀ A ∈ trees, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → compat a b
  maximal : ∀ A : Finset S, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → compat a b) → A.card ≤ rank

def triadMass (C : Finset T) (t : T) : ℝ :=
  if t ∈ C then 1/3 else 0

def averageTriadMarginal (F : Finset (Finset T)) (t : T) : ℝ :=
  (∑ C ∈ F, triadMass C t) / F.card

def averageTriadDistance (d : T → T → ℕ) (F : Finset (Finset T)) (r : ℕ) : ℝ :=
  (∑ C ∈ F, iidDistance d (triadMass C) r) / F.card

def mixtureEvidence {k : ℕ} (w : Fin k → ℝ) (p : Fin k → T → ℝ) (L : Fin g → T → ℝ) : ℝ :=
  ∑ c : Fin k, w c * ∏ i : Fin g, ∑ t : T, p c t * L i t

end
end PairDistanceConcordance
