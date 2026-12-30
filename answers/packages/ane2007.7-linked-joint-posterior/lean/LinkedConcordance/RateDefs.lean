module

public import LinkedConcordance.StateDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p k : ℕ}

inductive Event (n m p : ℕ)
  | coal (b c : Chromosome n m p)
  | cross (b : Chromosome n m p) (cut : Loci m)
  deriving DecidableEq, Fintype

def allowed (u : World n m p) (a : Event n m p) : Prop :=
  match a with
  | .coal b c => b ∈ u.val.chromosomes ∧ c ∈ u.val.chromosomes ∧ b ≠ c
  | .cross b d => b ∈ u.val.chromosomes ∧ (b.left d).carries ∧ (b.right d).carries

instance (u : World n m p) (a : Event n m p) : Decidable (allowed u a) := by
  cases a <;> unfold allowed <;> infer_instance

def nextState (s : State n m p) (a : Event n m p) : State n m p :=
  match a with
  | .coal b c => s.merge b c
  | .cross b d => s.split b d

def accepts (u v : World n m p) (a : Event n m p) : Prop :=
  allowed u a ∧ nextState u.val a = v.val

instance (u v : World n m p) (a : Event n m p) : Decidable (accepts u v a) :=
  inferInstanceAs (Decidable (allowed u a ∧ nextState u.val a = v.val))

structure Rates (m p k : ℕ) where
  coal : Fin p → Fin p → ℝ
  cross : Fin p → Loci m → ℝ
  locus : Fin k → Loci m
  mutation : Fin k → ℝ
  pairNonneg : ∀ i j, 0 ≤ coal i j
  cutNonneg : ∀ i d, 0 ≤ cross i d
  mutNonneg : ∀ j, 0 ≤ mutation j

def Rates.intensity (r : Rates m p k) (a : Event n m p) : ℝ :=
  match a with
  | .coal b c => r.coal b.population c.population / 2
  | .cross b d => r.cross b.population d

def Rates.out (r : Rates m p k) (u : World n m p) : ℝ :=
  ∑ a, if allowed u a then r.intensity a else 0

def Rates.flow (r : Rates m p k) (u v : World n m p) : ℝ :=
  ∑ a, if accepts u v a then r.intensity a else 0

def Rates.cost (r : Rates m p k) (u : World n m p) : ℝ :=
  ∑ j, ∑ _ ∈ u.val.chromosomes, r.mutation j

def Rates.Budget (r : Rates m p k) (n : ℕ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ u : World n m p, r.out u + 2 * r.cost u ≤ L

def Rates.graph (r : Rates m p k) (L : ℝ) (last : Bool) :
    Matrix (World n m p) (World n m p) ℝ :=
  Matrix.of fun u v =>
    if terminal u then (if last then 0 else (1 : Matrix (World n m p) _ ℝ) u v)
    else (if u = v then 1 - r.out u / L else 0) + r.flow u v / L

def mutationMark (j : Fin k) (A : Finset (Samples n)) : Pattern n k :=
  fun i z => decide (i = j ∧ z ∈ A)

def Rates.flips (r : Rates m p k) (L : ℝ) (u : World n m p) (d : Pattern n k) : ℝ :=
  if terminal u then 0 else
    ∑ j, ∑ b ∈ u.val.chromosomes,
      if d = mutationMark j (b.descendants (r.locus j)) then r.mutation j / L else 0

def Rates.generator (r : Rates m p k) :
    Matrix (World n m p) (World n m p) ℝ :=
  Matrix.of fun u v =>
    if terminal u then 0
    else r.flow u v - if u = v then r.out u else 0

def Rates.matches (r : Rates m p k) (L : ℝ) (last : Bool) (c : Chain (World n m p) n k) :
    Prop := c.graph = r.graph L last ∧ c.flip = r.flips L

end LinkedConcordance
