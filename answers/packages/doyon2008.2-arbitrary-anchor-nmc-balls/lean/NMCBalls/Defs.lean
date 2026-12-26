module

public import GDLCount.Defs
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace NMCBalls

open GDLCount
open GDLCount.Tree

namespace Tree

/-- Vertex weights may depend on the anchor at this actual gene position.
Equal subtree values need not have equal anchor assignments. -/
def weight {C R : Type*} [CommSemiring R]
    (v : GDLCount.Tree → C → C → R) (e : C → C → R) :
    (t : GDLCount.Tree) → Assignment C t → Assignment C t → R
  | .leaf x, b, a => v (.leaf x) b a
  | .fork l r, b, a => v (.fork l r) b.1 a.1 *
      (e a.1 (root l a.2.1) * weight v e l b.2.1 a.2.1) *
      (e a.1 (root r a.2.2) * weight v e r b.2.2 a.2.2)

def cost {C : Type*} (v : GDLCount.Tree → C → C → ℕ) (e : C → C → ℕ) :
    (t : GDLCount.Tree) → Assignment C t → Assignment C t → ℕ
  | .leaf x, b, a => v (.leaf x) b a
  | .fork l r, b, a => v (.fork l r) b.1 a.1 +
      (e a.1 (root l a.2.1) + cost v e l b.2.1 a.2.1) +
      (e a.1 (root r a.2.2) + cost v e r b.2.2 a.2.2)

noncomputable def dp {C R : Type*} [Fintype C] [CommSemiring R]
    (allowed : GDLCount.Tree → C → Prop) (rel : C → C → Prop)
    (v : GDLCount.Tree → C → C → R) (e : C → C → R) :
    (t : GDLCount.Tree) → Assignment C t → C → R := by
  classical
  exact fun t => match t with
    | .leaf x => fun b c => if allowed (.leaf x) c then v (.leaf x) b c else 0
    | .fork l r => fun b c => if allowed (.fork l r) c then
        v (.fork l r) b.1 c *
          (∑ d, if rel c d then e c d * dp allowed rel v e l b.2.1 d else 0) *
          (∑ d, if rel c d then e c d * dp allowed rel v e r b.2.2 d else 0)
      else 0

noncomputable def specification {C R : Type*} [Fintype C] [CommSemiring R]
    (allowed : GDLCount.Tree → C → Prop) (rel : C → C → Prop)
    (v : GDLCount.Tree → C → C → R) (e : C → C → R)
    (t : GDLCount.Tree) (b : Assignment C t) (c : C) : R := by
  classical
  exact ∑ a : Assignment C t,
    if Global allowed rel t a ∧ root t a = c then weight v e t b a else 0

end Tree

/-- Cell order along an ancestral chain. Incoming edges precede their lower
endpoint vertex. Only permitted cells enter a coordinate's rank. -/
def cellLevel (c : Cell) : ℕ := 2 * c.path.length + if c.edge then 0 else 1

/-- The original model excludes the LCA vertex at a forced duplication. -/
def forcedDuplication : GDLCount.Tree → Prop
  | .leaf _ => False
  | .fork l r => ∃ p, isLCA p (.fork l r) ∧ (isLCA p l ∨ isLCA p r)

/-- Doyon's coordinate chain A(u), for a non-root gene position. The query
pins the whole-tree root to the anchor, so its distance contribution is zero. -/
def covers (s : SpeciesTree) (t : GDLCount.Tree) (c : s.State) : Prop :=
  s.allowed t c ∧ (c.val.edge = true ∨ ¬ forcedDuplication t)

noncomputable def cellRank (s : SpeciesTree) (t : GDLCount.Tree) (c : s.State) : ℕ := by
  classical
  exact (Finset.univ.filter fun d : s.State =>
    covers s t d ∧ cellLevel d.val < cellLevel c.val).card

/-- Number of adjacent permitted-cell steps between two coordinates.
This is Doyon's coordinate NMC distance, using the allowed-cell chain. -/
noncomputable def coordinateDistance (s : SpeciesTree) (t : GDLCount.Tree)
    (b c : s.State) : ℕ :=
  (cellRank s t b - cellRank s t c) + (cellRank s t c - cellRank s t b)

noncomputable def nmcDistance (s : SpeciesTree) (t : GDLCount.Tree)
    (b a : Assignment s.State t) : ℕ :=
  Tree.cost (coordinateDistance s) (fun _ _ => 0) t b a

noncomputable def histogramAt (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (c : s.State) : Polynomial ℕ :=
  Tree.dp s.allowed (fun c d => compatible c.val d.val)
    (fun t b c => Polynomial.X ^ coordinateDistance s t b c)
    (fun _ _ => 1) t b c

noncomputable def histogram (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) : Polynomial ℕ :=
  histogramAt s t b (root t b)

noncomputable def sphere (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (c : s.State) (k : ℕ) :
    Finset (Assignment s.State t) := by
  classical
  exact Finset.univ.filter fun a =>
    Global s.allowed (fun c d => compatible c.val d.val) t a ∧
    root t a = c ∧ nmcDistance s t b a = k

noncomputable def ball (s : SpeciesTree) (t : GDLCount.Tree)
    (b : Assignment s.State t) (K : ℕ) :
    Finset (Assignment s.State t) := by
  classical
  exact Finset.univ.filter fun a =>
    Global s.allowed (fun c d => compatible c.val d.val) t a ∧
    root t a = root t b ∧ nmcDistance s t b a ≤ K

end NMCBalls
