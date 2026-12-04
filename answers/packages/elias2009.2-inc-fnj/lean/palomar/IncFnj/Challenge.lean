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

def JCDecay (d : ℝ) : ℝ := Real.exp (-4 * d / 3)

noncomputable def JCDistance (s : ℝ) : Option ℝ :=
  if 0 < s then some (-(3 : ℝ) / 4 * Real.log s) else none

noncomputable def JCMargin (r f : ℝ) : ℝ :=
  JCDecay r * (1 - Real.exp (-2 * f / 3))

noncomputable def JCBudget (n : ℕ) (r f delta : ℝ) : ℝ :=
  8 * Real.exp (8 * r / 3) / (9 * (1 - Real.exp (-2 * f / 3)) ^ 2) *
    Real.log ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / delta)

end IncFnj


namespace IncFnj

open Finset

theorem clique_fits {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {q f : ℝ} {a : Clade n}
    (hgood : Good trueD obs q f) (hclique : Clique obs q a) :
    Fits trueD obs f a := by
  sorry

theorem clique_square_bound {n : ℕ} (groups : Finset (Clade n))
    (hpartition : IsPartition groups) :
    (∑ a ∈ groups, a.card ^ 2) ≤ n ^ 2 := by
  sorry

theorem unrestricted_clique_recovery {n : ℕ} (solver : Components n)
    (target : Topology n) (trueD : Metric n) (obs : Observed n) (q0 f : ℝ)
    (groups : Finset (Clade n))
    (hsolver : CorrectOn solver target trueD obs q0 f)
    (hpartition : IsPartition groups) (hthreshold : f / 2 ≤ q0)
    (hgood : Good trueD obs (8 * q0) f)
    (hcliques : ∀ a ∈ groups, Clique obs (8 * q0) a) :
    assemble solver obs q0 groups = target := by
  sorry

theorem smaller_threshold {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {q r f : ℝ} (hqr : q ≤ r) (hgood : Good trueD obs r f) :
    Good trueD obs q f := by
  sorry

theorem jc_pair_error (D s r f : ℝ) (hf : 0 < f)
    (hcorrelation : |JCDecay D - s| < JCMargin r f)
    (hshort : D ≤ r ∨ ∃ z : ℝ, JCDistance s = some z ∧ z ≤ r) :
    ∃ z : ℝ, JCDistance s = some z ∧ |D - z| < f / 2 := by
  sorry

theorem jc_budget_tail (n m : ℕ) (r f delta : ℝ) (hn : 3 ≤ n)
    (hf : 0 < f) (hd0 : 0 < delta) (hd1 : delta < 1)
    (hsample : JCBudget n r f delta ≤ (m : ℝ)) :
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp (-(9 : ℝ) * m * JCMargin r f ^ 2 / 8) ≤ delta := by
  sorry

theorem recovery_on_jc_correlation_event {n : ℕ} (solver : Components n)
    (target : Topology n) (trueD : Metric n) (corr : Metric n)
    (q0 r f : ℝ) (groups : Finset (Clade n))
    (hsolver : CorrectOn solver target trueD
      (fun a b => JCDistance (corr a b)) q0 f)
    (hf : 0 < f) (hpartition : IsPartition groups) (hthreshold : f / 2 ≤ q0) (hr : 8 * q0 ≤ r)
    (hcliques : ∀ a ∈ groups, Clique (fun x y => JCDistance (corr x y)) (8 * q0) a)
    (hcorrelation : ∀ a b : Fin n, a ≠ b → |JCDecay (trueD a b) - corr a b| < JCMargin r f) :
    assemble solver (fun a b => JCDistance (corr a b)) q0 groups = target := by
  sorry

end IncFnj
