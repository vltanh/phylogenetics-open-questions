import Mathlib

namespace DirectHomology

open scoped BigOperators

variable {k : ℕ} {lengths : Fin k → ℕ}

abbrev Residue (lengths : Fin k → ℕ) := Σ i : Fin k, Fin (lengths i)
abbrev Block (lengths : Fin k → ℕ) := Finset (Residue lengths)
abbrev Homology (lengths : Fin k → ℕ) := Finset (Block lengths)

def leafSet (a : Block lengths) : Finset (Fin k) :=
  a.image fun x => x.1

def Edge (h : Homology lengths) (a b : Block lengths) : Prop :=
  a ∈ h ∧ b ∈ h ∧
    ∃ x ∈ a, ∃ y ∈ b, x.1 = y.1 ∧ y.2.val = x.2.val + 1

def Incomparable (h : Homology lengths) (a b : Block lengths) : Prop :=
  ¬Relation.TransGen (Edge h) a b ∧ ¬Relation.TransGen (Edge h) b a

def IsFeasible (h : Homology lengths) : Prop :=
  (∀ x : Residue lengths, ∃! a : Block lengths, a ∈ h ∧ x ∈ a) ∧
  (∀ a ∈ h, a.Nonempty ∧ Set.InjOn (fun x : Residue lengths => x.1) a) ∧
  (∀ a ∈ h, ¬Relation.TransGen (Edge h) a a)

def merge (h : Homology lengths) (a b : Block lengths) : Homology lengths :=
  insert (a ∪ b) ((h.erase a).erase b)

def split (h : Homology lengths) (a b : Block lengths) : Homology lengths :=
  insert a (insert b (h.erase (a ∪ b)))

def ConnectedMove (h h' : Homology lengths) : Prop :=
  IsFeasible h ∧ IsFeasible h' ∧
    ∃ a b, a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧
      ((a ∈ h ∧ b ∈ h ∧ Incomparable h a b ∧ h' = merge h a b) ∨
       (a ∪ b ∈ h ∧ h' = split h a b))

def CrossCut (a b : Block lengths) (cut : Finset (Fin k)) : Prop :=
  cut ∩ leafSet (a ∪ b) = leafSet a ∨ cut ∩ leafSet (a ∪ b) = leafSet b

noncomputable def treeCount (cuts : List (Finset (Fin k))) (a b : Block lengths) : ℕ := by
  classical
  exact (cuts.filter fun cut => decide (CrossCut a b cut)).length

def anchorMass (n : ℕ) : ℚ := (1 : ℚ) / n.choose 2

def mergeMass (n : ℕ) (a b : Block lengths) : ℚ :=
  ((a.card * b.card : ℕ) : ℚ) * anchorMass n

noncomputable def guidedFactor (cuts : List (Finset (Fin k))) (ε : ℚ) (a b : Block lengths) : ℚ :=
  ε / (2 : ℚ) ^ (a.card + b.card - 2) +
    (1 - ε) * (treeCount cuts a b : ℚ) / cuts.length

noncomputable def splitMass (n : ℕ) (cuts : List (Finset (Fin k))) (ε : ℚ)
    (a b : Block lengths) : ℚ := by
  classical
  exact ∑ _ ∈ a ×ˢ b, anchorMass n *
    (ε / (2 : ℚ) ^ (a.card + b.card - 2) +
      (∑ cut ∈ cuts.toFinset,
        if CrossCut a b cut then (cuts.count cut : ℚ) else 0) *
      (1 - ε) / cuts.length)

def mhFlux (x y qxy qyx : ℚ) : ℚ :=
  if x * qxy = 0 then 0 else x * qxy * min 1 ((y * qyx) / (x * qxy))

noncomputable def maximalBlocks (i : Homology lengths) : Homology lengths := by
  classical
  exact i.filter (fun a => ¬∃ b ∈ i, Edge i a b)

noncomputable def prefixCount : ℕ → Homology lengths → ℕ
  | 0, i => if i = ∅ then 1 else 0
  | fuel + 1, i => if i = ∅ then 1
      else ∑ a ∈ maximalBlocks i, prefixCount fuel (i.erase a)

noncomputable def enumerateDisplays : ℕ → Homology lengths → List (List (Block lengths))
  | 0, i => if i = ∅ then [[]] else []
  | fuel + 1, i => if i = ∅ then [[]]
      else (maximalBlocks i).toList.flatMap fun a =>
        (enumerateDisplays fuel (i.erase a)).map fun «prefix» => «prefix» ++ [a]

section Projection
variable {X H : Type} [Fintype X] [Fintype H] [DecidableEq H]

noncomputable def marginal (mass : X → ℝ) (proj : X → H) (h : H) : ℝ :=
  ∑ x, if proj x = h then mass x else 0

noncomputable def blockFlux (mass : X → ℝ) (p : X → X → ℝ)
    (proj : X → H) (h h' : H) : ℝ :=
  ∑ x, ∑ y, if proj x = h ∧ proj y = h' then mass x * p x y else 0

noncomputable def projectionKernel (mass : X → ℝ) (p : X → X → ℝ)
    (proj : X → H) (h h' : H) : ℝ :=
  blockFlux mass p proj h h' / marginal mass proj h

noncomputable def objective {S : Type} [Fintype S]
    (mass : S → ℝ) (p : S → S → ℝ) (f g : S → ℝ) : ℝ :=
  2 * (∑ x, mass x * f x * g x) -
    (∑ x, mass x * g x * (g x - ∑ y, p x y * g y))

end Projection

end DirectHomology
