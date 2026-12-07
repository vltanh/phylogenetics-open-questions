module

public import Mathlib

@[expose] public section

namespace MRPPhase

open scoped BigOperators Topology
open Filter

abbrev Leaves (m : ℕ) := Finset (Fin m)
abbrev Splits (m : ℕ) := Finset (Leaves m)

def allLeaves (m : ℕ) : Leaves m := Finset.univ

/-- Orient a split away from the greatest leaf of its source set. -/
def oriented {m : ℕ} (Y A : Leaves m) : Prop :=
  ∀ a ∈ A, ∃ b ∈ Y, a < b

def validSplit {m : ℕ} (Y A : Leaves m) : Prop :=
  A ⊆ Y ∧ 2 ≤ A.card ∧ 2 ≤ (Y \ A).card ∧ oriented Y A

def validTree {m : ℕ} (Y : Leaves m) (C : Splits m) : Prop :=
  (∀ A ∈ C, validSplit Y A) ∧
  (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧ C.card = Y.card - 3

abbrev Tree {m : ℕ} (Y : Leaves m) := {C : Splits m // validTree Y C}

noncomputable instance {m : ℕ} (Y : Leaves m) : Fintype (Tree Y) := by
  classical
  exact Fintype.ofFinite _

noncomputable def orient {m : ℕ} (Y A : Leaves m) : Leaves m := by
  classical
  exact if oriented Y A then A else Y \ A

noncomputable def restrict {m : ℕ} (Y : Leaves m) (C : Splits m) : Splits m := by
  classical
  exact (C.image (fun A => orient Y (A ∩ Y))).filter (validSplit Y)

def vertices {m : ℕ} (Y : Leaves m) (C : Splits m) : Splits m :=
  insert Y (C ∪ Y.image (fun a => {a}))

def properSubset {m : ℕ} (A B : Leaves m) : Prop := A ⊆ B ∧ A ≠ B

def childParent {m : ℕ} (V : Splits m) (A B : Leaves m) : Prop :=
  properSubset A B ∧ ¬ ∃ C ∈ V, properSubset A C ∧ properSubset C B

noncomputable def changes {m : ℕ} (V : Splits m) (h : Leaves m → Bool) : ℕ := by
  classical
  exact ∑ A ∈ V, ∑ B ∈ V, if childParent V A B ∧ h A ≠ h B then 1 else 0

noncomputable def parsimony {m : ℕ} (Y : Leaves m) (C : Splits m) (split : Leaves m) : ℕ :=
  sInf {cost | ∃ h : Leaves m → Bool,
    (∀ a ∈ Y, h {a} = decide (a ∈ split)) ∧ changes (vertices Y C) h = cost}

noncomputable def loss {m : ℕ} (Y : Leaves m) (input candidate : Splits m) : ℕ :=
  ∑ A ∈ input, parsimony Y candidate A

structure ErrorSchedule (m : ℕ) where
  sites : ℕ → Leaves m
  beta : ℕ → ℝ
  distance : Leaves m → Splits m → Splits m → ℝ

abbrev Candidate (m : ℕ) := Tree (allLeaves m)

noncomputable def weight {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (i : ℕ) (U : Tree (s.sites i)) : ℝ :=
  Real.exp (-s.beta i * s.distance (s.sites i) U.val (restrict (s.sites i) truth.val))

noncomputable def sourceProbability {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (i : ℕ) (U : Tree (s.sites i)) : ℝ :=
  weight s truth i U / (∑ V : Tree (s.sites i), weight s truth i V)

noncomputable def contrast {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (i : ℕ) (U : Tree (s.sites i)) : ℝ :=
  let Y := s.sites i
  (loss Y U.val (restrict Y rival.val) : ℝ) - (loss Y U.val (restrict Y truth.val) : ℝ)

noncomputable def mean {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) (i : ℕ) : ℝ :=
  ∑ U : Tree (s.sites i), sourceProbability s truth i U * contrast s truth rival i U

noncomputable def cumMean {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, mean s truth rival i

noncomputable def cumVar {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ U : Tree (s.sites i),
    sourceProbability s truth i U * (contrast s truth rival i U - mean s truth rival i)^2

abbrev Samples {m : ℕ} (s : ErrorSchedule m) (n : ℕ) := ∀ i : Fin n, Tree (s.sites i.val)

noncomputable def profileMass {m n : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (inputs : Samples s n) : ℝ :=
  ∏ i : Fin n, sourceProbability s truth i.val (inputs i)

noncomputable def profileGap {m n : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (inputs : Samples s n) : ℝ :=
  ∑ i : Fin n, contrast s truth rival i.val (inputs i)

noncomputable def pairWin {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) (n : ℕ) : ℝ := by
  classical
  exact ∑ inputs : Samples s n,
    if 0 < profileGap s truth rival inputs then profileMass s truth inputs else 0

noncomputable def optProbability {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (strict : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ inputs : Samples s n,
    if (∀ rival : Candidate m, rival ≠ truth →
      if strict then 0 < profileGap s truth rival inputs else 0 ≤ profileGap s truth rival inputs)
    then profileMass s truth inputs else 0

def consistent {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m) : Prop :=
  Tendsto (optProbability s truth true) atTop (𝓝 1)

noncomputable def refCount {m : ℕ} (Y : Leaves m) (S : Splits m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun U : Tree Y => S ⊆ U.val)).card

noncomputable def splitWeight {m : ℕ} (Y : Leaves m) (truth : Tree Y) (S : Splits m) (q : ℝ) : ℝ :=
  ∑ B ∈ truth.val.powerset, (q-1)^B.card * (refCount Y (B ∪ S) : ℝ)

def phasePolynomial (q : ℝ) : ℝ := q^3 + 3*q^2 - 10

noncomputable def criticalQ : ℝ := sInf {q : ℝ | 1 < q ∧ phasePolynomial q = 0}

end MRPPhase
