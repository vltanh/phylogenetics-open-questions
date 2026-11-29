module

public import NMCBalls.Defs

@[expose] public section

namespace NMCBalls

open GDLCount
open GDLCount.Tree

/-- Child cells and their exact distances. Each child distance is bounded by
the parent distance, because every local contribution is nonnegative. -/
abbrev Choice (s : SpeciesTree) (k : ℕ) :=
  s.State × s.State × Fin (k + 1) × Fin (k + 1)

namespace Choice
abbrev leftCell {s k} (p : Choice s k) := p.1
abbrev rightCell {s k} (p : Choice s k) := p.2.1
abbrev leftCost {s k} (p : Choice s k) : ℕ := p.2.2.1.val
abbrev rightCost {s k} (p : Choice s k) : ℕ := p.2.2.2.val
end Choice

/-- The finite list of productive productions is computed from the DP table.
No complete reconciliation is enumerated to construct this set. -/
noncomputable def productions (s : SpeciesTree) (l r : GDLCount.Tree)
    (b : Assignment s.State (.fork l r)) (c : s.State) (k : ℕ) :
    Finset (Choice s k) := by
  classical
  exact Finset.univ.filter fun p =>
    s.allowed (.fork l r) c ∧
    compatible c.val p.leftCell.val ∧ compatible c.val p.rightCell.val ∧
    0 < (histogramAt s l b.2.1 p.leftCell).coeff p.leftCost ∧
    0 < (histogramAt s r b.2.2 p.rightCell).coeff p.rightCost ∧
    coordinateDistance s (.fork l r) b.1 c + p.leftCost + p.rightCost = k

/-- A production generates a mapping by joining its two child mappings. -/
noncomputable def generates (s : SpeciesTree) (l r : GDLCount.Tree)
    (b : Assignment s.State (.fork l r)) (c : s.State) (k : ℕ)
    (p : Choice s k) (a : Assignment s.State (.fork l r)) : Prop :=
  a.1 = c ∧ a.2.1 ∈ sphere s l b.2.1 p.leftCell p.leftCost ∧
    a.2.2 ∈ sphere s r b.2.2 p.rightCell p.rightCost

/-- An explicit recursive production trace. The type contains only finite
cell/cost choices and a trace at each child, with the actual gene shape. -/
@[reducible] def Trace (s : SpeciesTree) : GDLCount.Tree → ℕ → Type
  | .leaf _, _ => PUnit
  | .fork l r, k => Σ p : Choice s k,
      Trace s l p.leftCost × Trace s r p.rightCost

noncomputable def validTrace (s : SpeciesTree) :
    (t : GDLCount.Tree) → Assignment s.State t → (c : s.State) →
      (k : ℕ) → Trace s t k → Prop
  | .leaf x, b, c, k, _ =>
      s.allowed (.leaf x) c ∧ coordinateDistance s (.leaf x) b c = k
  | .fork l r, b, c, k, tr =>
      tr.1 ∈ productions s l r b c k ∧
      validTrace s l b.2.1 tr.1.leftCell tr.1.leftCost tr.2.1 ∧
      validTrace s r b.2.2 tr.1.rightCell tr.1.rightCost tr.2.2

def decode (s : SpeciesTree) : (t : GDLCount.Tree) → (c : s.State) →
    (k : ℕ) → Trace s t k → Assignment s.State t
  | .leaf _, c, _, _ => c
  | .fork l r, c, _, tr =>
      (c, decode s l tr.1.leftCell tr.1.leftCost tr.2.1,
        decode s r tr.1.rightCell tr.1.rightCost tr.2.2)

abbrev BallTrace (s : SpeciesTree) (t : GDLCount.Tree) (K : ℕ) :=
  Σ k : Fin (K + 1), Trace s t k.val

noncomputable def validBallTrace (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (K : ℕ) (tr : BallTrace s t K) : Prop :=
  validTrace s t b (root t b) tr.1.val tr.2

def decodeBall (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (K : ℕ) (tr : BallTrace s t K) :
    Assignment s.State t :=
  decode s t (root t b) tr.1.val tr.2

end NMCBalls
