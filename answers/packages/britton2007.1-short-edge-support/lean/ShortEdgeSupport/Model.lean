import Mathlib

open MeasureTheory Classical
open scoped BigOperators Topology
open Filter

namespace ShortEdgeSupport

abbrev Pattern (r m : ℕ) := Fin m → Fin r
abbrev Fidelities (v : ℕ) := Fin v → ℝ

structure TreeRep (m v : ℕ) where
  root : Fin v
  parent : Fin v → Fin v
  leaf : Fin m ↪ Fin v

def adjacent (T : TreeRep m v) (a b : Fin v) : Prop :=
  a ≠ b ∧ (T.parent a = b ∨ T.parent b = a)

noncomputable def validTree (T : TreeRep m v) : Prop :=
  T.parent T.root = T.root ∧
  (∀ u, ∃ j : ℕ, (T.parent^[j]) u = T.root) ∧
  (∀ u, (Finset.univ.filter fun a => adjacent T a u).card =
    if ∃ i, T.leaf i = u then 1 else 3)

def sameTopology (T U : TreeRep m v) : Prop :=
  ∃ s : Fin v ≃ Fin v,
    (∀ i, s (T.leaf i) = U.leaf i) ∧
    (∀ a b, adjacent T a b ↔ adjacent U (s a) (s b))

def allTopologies (trees : ι → TreeRep m v) : Prop :=
  (∀ i, validTree (trees i)) ∧
  (∀ T, validTree T → ∃ i, sameTopology T (trees i)) ∧
  (∀ i j, sameTopology (trees i) (trees j) → i = j)

def physical (f : Fidelities v) : Prop :=
  ∀ u, f u ∈ Set.Icc (0 : ℝ) 1

def fixedBackground (T : TreeRep m v) (e : Fin v) (f : Fidelities v) : Prop :=
  e ≠ T.root ∧
  (∀ i, e ≠ T.leaf i ∧ T.parent e ≠ T.leaf i) ∧
  (∀ u, f u ∈ Set.Ioo (0 : ℝ) 1)

noncomputable def shortFidelity (e : Fin v) (f : Fidelities v) (eps : ℝ) :
    Fidelities v :=
  fun u => if u = e then 1 - eps else f u

noncomputable def transition (f : ℝ) (a b : Fin r) : ℝ :=
  (1 - f) / r + if a = b then f else 0

noncomputable def law (T : TreeRep m v) (f : Fidelities v) (x : Pattern r m) : ℝ :=
  (∑ s : Fin v → Fin r,
    if ∀ i, s (T.leaf i) = x i then
      ∏ u : Fin v, if u = T.root then 1 else transition (f u) (s (T.parent u)) (s u)
    else 0) / r

def positiveLaw (P : Pattern r m → ℝ) : Prop :=
  (∀ x, 0 < P x) ∧ ∑ x, P x = 1

noncomputable def empirical (x : ℕ → Pattern r m) (n : ℕ) (a : Pattern r m) : ℝ :=
  (Finset.univ.filter fun i : Fin n => x i = a).card / (n : ℝ)

noncomputable def likelihood (T : TreeRep m v) (f : Fidelities v)
    (x : Fin n → Pattern r m) : ℝ :=
  ∏ i, law T f (x i)

noncomputable def likelihoodProfile (T : TreeRep m v) (x : Fin n → Pattern r m) : ℝ :=
  sSup {s | ∃ f, physical f ∧ s = likelihood T f x}

noncomputable def priorEvidence (T : TreeRep m v) (π : Measure (Fidelities v))
    (x : Fin n → Pattern r m) : ℝ :=
  ∫ f in {f | physical f}, likelihood T f x ∂π

def fullSupport (π : Measure (Fidelities v)) : Prop :=
  π Set.univ = 1 ∧
  ∀ U : Set (Fidelities v), IsOpen U →
    (∃ f ∈ U, ∀ i, f i ∈ Set.Ioo (0 : ℝ) 1) → 0 < π (U ∩ {f | physical f})

noncomputable def posterior [Fintype ι] (trees : ι → TreeRep m v)
    (π : ι → Measure (Fidelities v)) (w : ι → ℝ)
    (x : Fin n → Pattern r m) (i : ι) : ℝ :=
  w i * priorEvidence (trees i) (π i) x /
    ∑ j, w j * priorEvidence (trees j) (π j) x

def mlSelection (trees : ι → TreeRep m v)
    (fit : ∀ n, (Fin n → Pattern r m) → ι) : Prop :=
  ∀ n x j, likelihoodProfile (trees j) x ≤ likelihoodProfile (trees (fit n x)) x

noncomputable def bootstrap [DecidableEq ι]
    (fit : ∀ n, (Fin n → Pattern r m) → ι) (x : ℕ → Pattern r m) (n : ℕ) (i : ι) : ℝ :=
  ∑ y : Fin n → Pattern r m, if fit n y = i then ∏ k, empirical x n (y k) else 0

noncomputable def weightedScore (R Q : Pattern r m → ℝ) : EReal :=
  if ∃ x, 0 < R x ∧ Q x ≤ 0 then ⊥
  else ((∑ x, R x * Real.log (Q x)) : ℝ)

noncomputable def populationProfile (T : TreeRep m v) (R : Pattern r m → ℝ) : EReal :=
  sSup {s | ∃ f, physical f ∧ s = weightedScore R (law T f)}

noncomputable def divergence (P Q : Pattern r m → ℝ) : EReal :=
  if ∃ x, 0 < P x ∧ Q x ≤ 0 then ⊤
  else ((∑ x, P x * Real.log (P x / Q x)) : ℝ)

noncomputable def bayesRate (trees : ι → TreeRep m v) (truth : ι)
    (P : Pattern r m → ℝ) : EReal :=
  sInf {c | ∃ j, j ≠ truth ∧ ∃ f, physical f ∧ c = divergence P (law (trees j) f)}

end ShortEdgeSupport
