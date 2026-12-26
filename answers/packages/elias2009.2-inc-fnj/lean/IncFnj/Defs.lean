import Mathlib

namespace IncFnj

open Finset

abbrev Clade (n : ℕ) := Finset (Fin n)

/-- Both sides of each nontrivial unrooted split are represented. -/
abbrev Topology (n : ℕ) := Finset (Clade n)

abbrev Metric (n : ℕ) := Fin n → Fin n → ℝ

/-- A missing entry is a saturated estimate, interpreted as positive infinity. -/
abbrev Observed (n : ℕ) := Fin n → Fin n → Option ℝ

def Restrict {n : ℕ} (t : Topology n) (a : Clade n) : Topology n :=
  (t.image (fun side => side ∩ a)).filter fun side =>
    2 ≤ side.card ∧ 2 ≤ (a \ side).card

def Short {n : ℕ} (d : Observed n) (q : ℝ) (a b : Fin n) : Prop :=
  ∃ z : ℝ, d a b = some z ∧ z ≤ q

def Good {n : ℕ} (trueD : Metric n) (obs : Observed n) (q f : ℝ) : Prop :=
  ∀ a b : Fin n, a ≠ b → (trueD a b ≤ q ∨ Short obs q a b) →
    ∃ z : ℝ, obs a b = some z ∧ |trueD a b - z| < f / 2

def Clique {n : ℕ} (obs : Observed n) (q : ℝ) (a : Clade n) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, x ≠ y → Short obs q x y

def IsPartition {n : ℕ} (groups : Finset (Clade n)) : Prop :=
  groups.biUnion id = univ ∧
    ∀ a ∈ groups, ∀ b ∈ groups, a ≠ b → Disjoint a b

def Fits {n : ℕ} (trueD : Metric n) (obs : Observed n) (f : ℝ)
    (a : Clade n) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, x ≠ y →
    ∃ z : ℝ, obs x y = some z ∧ |trueD x y - z| < f / 2

/-- Abstract topology and cost interface for the two published subroutines.
The FNJ field uses the radius on each induced tree. INC's field is its
distorted-metric theorem with a constraint that contains the true insertion. -/
structure Components (n : ℕ) where
  localFnj : Observed n → Clade n → Topology n
  constrainedInc : Observed n → ℝ → (Clade n → Topology n) →
    Finset (Clade n) → Topology n

structure CorrectOn {n : ℕ} (solver : Components n)
    (target : Topology n) (trueD : Metric n) (obs : Observed n) (q0 f : ℝ) : Prop where
  fnjRadius : ∀ a : Clade n, Fits trueD obs f a →
    solver.localFnj obs a = Restrict target a
  incRecovery : ∀ (groups : Finset (Clade n)) (localTrees : Clade n → Topology n),
    IsPartition groups → f / 2 ≤ q0 → Good trueD obs (8 * q0) f →
    (∀ a ∈ groups, localTrees a = Restrict target a) →
    solver.constrainedInc obs q0 localTrees groups = target

def assemble {n : ℕ} (solver : Components n) (obs : Observed n) (q0 : ℝ)
    (groups : Finset (Clade n)) : Topology n :=
  solver.constrainedInc obs q0 (solver.localFnj obs) groups

noncomputable def JCDecay (d : ℝ) : ℝ := Real.exp (-4 * d / 3)

noncomputable def JCDistance (s : ℝ) : Option ℝ :=
  if 0 < s then some (-(3 : ℝ) / 4 * Real.log s) else none

noncomputable def JCMargin (r f : ℝ) : ℝ :=
  JCDecay r * (1 - Real.exp (-2 * f / 3))

noncomputable def JCBudget (n : ℕ) (r f delta : ℝ) : ℝ :=
  8 * Real.exp (8 * r / 3) / (9 * (1 - Real.exp (-2 * f / 3)) ^ 2) *
    Real.log ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / delta)

/-- One ordered representative for each unordered pair of distinct leaves. -/
abbrev LeafPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- JC4 correlation estimated from a sample of mismatch indicators. -/
noncomputable def estimatedCorrelation {Ω : Type} {m : ℕ} (X : Fin m → Ω → ℝ)
    (ω : Ω) : ℝ := 1 - 4 / 3 * ((∑ i : Fin m, X i ω) / m)

end IncFnj
