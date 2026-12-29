module

public import HybridIndegree.Defs
public import Mathlib.Data.Fintype.Basic

@[expose] public section

noncomputable section

namespace HybridIndegree

/-- The hybrid is 9, its parents are 2, 3, 4, and the fork at 1
has a side leaf 5. The parent witnesses are 6, 7, 8. -/
def oneForkParents (v : Vertex 10) : Finset (Vertex 10) :=
  match v.val with
  | 0 => ∅
  | 1 | 3 | 4 => {0}
  | 2 | 5 => {1}
  | 6 => {2}
  | 7 => {3}
  | 8 => {4}
  | 9 => {2, 3, 4}
  | _ => {9}

def oneForkObserved : Finset (Vertex 10) := {0, 5, 6, 7, 8, 10}

abbrev ForkInterval := {t : ℝ // 1 / 8 < t ∧ t < 3 / 8}

def oneForkProbability (t : ℝ) (v p : Vertex 10) : ℝ :=
  if v = 9 then
    if p = 2 then 1 / 2 else if p = 3 then t else 1 / 2 - t
  else 1

def oneForkWeight (t : ℝ) (v : Vertex 10) : ℝ :=
  match v.val with
  | 0 | 9 => 0
  | 3 => (1 / 4) / t
  | 4 => (1 / 4) / (1 / 2 - t)
  | 7 => 2 - (1 / 4) / t
  | 8 => 2 - (1 / 4) / (1 / 2 - t)
  | _ => 1

/-- The single-side condition with the fork one arc from the parent
and one arc from its side observation. -/
def DirectSide {n : ℕ} (G : NormalNetwork n) (h p g z : Vertex n) : Prop :=
  p ∈ G.parents h ∧ p ≠ z ∧ z ∈ G.observed ∧ G.parents p = {g} ∧
  G.parents z = {g} ∧ ∀ q ∈ G.parents h, q ≠ p → ¬ G.toNetwork.Ancestor g q

end HybridIndegree
