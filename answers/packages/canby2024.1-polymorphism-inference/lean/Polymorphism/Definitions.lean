module
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
@[expose] public section

open scoped BigOperators
open Filter

namespace Polymorphism

inductive Similarity
  | exactMatch
  | jaccard
  | independentDraw
  deriving DecidableEq

noncomputable def score {α : Type} [DecidableEq α] (kind : Similarity) (a b : Finset α) : ℝ :=
  match kind with
  | .exactMatch => if a = b then 1 else 0
  | .jaccard => ((a ∩ b).card : ℝ) / ((a ∪ b).card : ℝ)
  | .independentDraw => ((a ∩ b).card : ℝ) / ((a.card : ℝ) * (b.card : ℝ))

noncomputable def witnessFactor (kind : Similarity) : ℝ :=
  match kind with
  | .exactMatch => 1
  | .jaccard => 1 / 2
  | .independentDraw => 1 / 4

structure Rates where
  birth : ℝ
  death : ℕ → ℝ
  capacity : Option ℕ
  birth_pos : 0 < birth
  death_nonneg : ∀ i, 0 ≤ death i
  death_one : death 1 = 0
  cap_min : ∀ k, capacity = some k → 2 ≤ k

-- Label zero is ancestral. Births use disjoint ranges on the shared lineage and each descendant.
abbrev Label (budget : ℕ) := Fin (3 * budget + 1)
abbrev State (budget : ℕ) :=
  (Finset (Label budget) × Fin (budget + 1)) ⊕ Unit

noncomputable def killed {budget : ℕ} : State budget := .inr ()

noncomputable def restart {budget : ℕ} (state : State budget) : State budget :=
  match state with
  | .inl (labels, _) => .inl (labels, 0)
  | .inr _ => killed

noncomputable def root (budget : ℕ) : State budget := .inl ({0}, 0)

noncomputable def freshLabel {budget : ℕ} (segment : Fin 3) (index : ℕ)
    (hindex : index < budget) : Label budget :=
  ⟨segment.val * budget + index + 1, by
    have hseg : segment.val ≤ 2 := by omega
    calc
      segment.val * budget + index + 1 < 2 * budget + budget + 1 := by
        have hprod := Nat.mul_le_mul_right budget hseg
        omega
      _ = 3 * budget + 1 := by omega⟩

noncomputable def birthTarget {budget : ℕ} (segment : Fin 3)
    (labels : Finset (Label budget)) (count : Fin (budget + 1)) : State budget :=
  if h : count.val < budget then
    .inl (insert (freshLabel segment count.val h) labels, ⟨count.val + 1, by omega⟩)
  else
    killed

noncomputable def eventRate {budget : ℕ} (rates : Rates) (segment : Fin 3)
    (x y : State budget) : ℝ :=
  match x with
  | .inr _ => 0
  | .inl (labels, count) =>
    (if labels.Nonempty ∧ rates.capacity.all (fun cap => decide (labels.card < cap))
        ∧ y = birthTarget segment labels count then rates.birth else 0) +
      (if 1 < labels.card then
        ∑ a ∈ labels, if y = .inl (labels.erase a, count)
          then rates.death labels.card / (labels.card : ℝ) else 0
       else 0)

noncomputable def generator {budget : ℕ} (rates : Rates) (segment : Fin 3) :
    Matrix (State budget) (State budget) ℝ :=
  fun x y => if x = y then -(∑ z, if z = x then 0 else eventRate rates segment x z)
    else eventRate rates segment x y

noncomputable def exitBound (rates : Rates) (budget : ℕ) : ℝ :=
  rates.birth + ∑ n : Fin (3 * budget + 2), rates.death n.val

noncomputable def poissonMass (mean : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-mean) * mean ^ j / (j.factorial : ℝ)

noncomputable def omittedMass (mean : ℝ) (j : ℕ) : ℝ :=
  1 - ∑ i ∈ Finset.range (j + 1), poissonMass mean i

noncomputable def transitionTerm {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r : ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  (1 + r⁻¹ • q) ^ j

noncomputable def transition {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t : ℝ) (x y : ι) : ℝ :=
  ∑' j : ℕ, poissonMass (r * t) j * transitionTerm q r j x y

noncomputable def transitionPartial {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Matrix ι ι ℝ) (r t : ℝ) (j : ℕ) (x y : ι) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), poissonMass (r * t) i * transitionTerm q r i x y

noncomputable def cleanTransition {budget : ℕ} (rates : Rates) (segment : Fin 3)
    (duration : ℝ) : Matrix (State budget) (State budget) ℝ :=
  transition (generator rates segment) (exitBound rates budget) duration

noncomputable def outcome {budget : ℕ} (kind : Similarity) (x y : State budget) : ℝ :=
  match x, y with
  | .inl (a, _), .inl (b, _) => score kind a b
  | _, _ => 0

/-- The two-tip law with killing after budget + 1 births on any one segment. -/
noncomputable def truncatedScore (rates : Rates) (kind : Similarity) (budget : ℕ)
    (height sharedDepth : ℝ) : ℝ :=
  ∑ a : State budget, cleanTransition rates 0 sharedDepth (root budget) a *
    ∑ x : State budget, ∑ y : State budget,
      cleanTransition rates 1 (height - sharedDepth) (restart a) x *
      cleanTransition rates 2 (height - sharedDepth) (restart a) y *
      outcome kind x y

noncomputable def clockGap (rates : Rates) (kind : Similarity) (height u v : ℝ) : ℝ :=
  witnessFactor kind * rates.birth * (v - u) *
    Real.exp (-2 * (rates.birth + rates.death 2) * height)

noncomputable def closePairsPreserved {α : Type} (clean empirical : α → α → ℝ)
    (gap : ℝ) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    gap ≤ clean x y - clean x z → gap ≤ clean x y - clean y z →
    empirical x z < empirical x y ∧ empirical y z < empirical x y

noncomputable def errorBound (n m : ℕ) (gap contamination : ℝ) : ℝ :=
  2 * (n.choose 2 : ℝ) * Real.exp (-(m : ℝ) * (gap - 2 * contamination)^2 / 2)

noncomputable def stochasticGenerator {ι : Type} [Fintype ι]
    (q : Matrix ι ι ℝ) : Prop :=
  (∀ x y, x ≠ y → 0 ≤ q x y) ∧ (∀ x, ∑ y, q x y = 0)

noncomputable def contactTransmission (contact susceptibility : ℝ) : ℝ := contact * susceptibility

end Polymorphism
