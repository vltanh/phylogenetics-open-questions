module

public import GDLCount.Counting
public import GDLCount.CostDefs

@[expose] public section

namespace GDLCount.Tree

variable {C : Type*}

 theorem weight_X_eq (v : Tree → C → ℕ) (e : C → C → ℕ)
    (t : Tree) (a : Assignment C t) :
    weight (fun t c => (Polynomial.X : Polynomial ℕ) ^ v t c)
      (fun c d => (Polynomial.X : Polynomial ℕ) ^ e c d) t a =
      (Polynomial.X : Polynomial ℕ) ^ cost v e t a := by
  induction t with
  | leaf x => rfl
  | fork l r il ir => simp [weight, cost, il, ir, pow_add]

/-- Uniform degree bound from local event bounds; leaves have zero cost. -/
theorem cost_bound (v : Tree → C → ℕ) (e : C → C → ℕ)
    (allowed : Tree → C → Prop) (rel : C → C → Prop)
    (D L : ℕ)
    (hleaf : ∀ x c, allowed (.leaf x) c → v (.leaf x) c = 0)
    (hvertex : ∀ l r c, v (.fork l r) c ≤ D)
    (hedge : ∀ c d, e c d ≤ L)
    (t : Tree) (a : Assignment C t) (ha : Local allowed rel t a) :
    cost v e t a ≤ t.internal * (D + 2 * L) := by
  induction t with
  | leaf x => simpa [cost, internal, hleaf x a ha]
  | fork l r il ir =>
      have hl := il a.2.1 ha.2.2.2.1
      have hr := ir a.2.2 ha.2.2.2.2
      have hv := hvertex l r a.1
      have hel := hedge a.1 (root l a.2.1)
      have her := hedge a.1 (root r a.2.2)
      dsimp [cost, internal]
      calc
        _ ≤ D + (L + l.internal * (D + 2 * L)) +
            (L + r.internal * (D + 2 * L)) :=
          Nat.add_le_add (Nat.add_le_add hv (Nat.add_le_add hel hl))
            (Nat.add_le_add her hr)
        _ = _ := by simp [Nat.add_mul, Nat.mul_add, two_mul]; omega

end GDLCount.Tree

namespace GDLCount.SpeciesTree

 theorem vertexCost_le (s : SpeciesTree) (D : ℕ) (t : Tree) (c : s.State) :
    vertexCost D t c ≤ D := by
  unfold vertexCost
  split <;> simp

 theorem leaf_cost_zero (s : SpeciesTree) (D : ℕ) (x : Path) (c : s.State)
    (h : s.allowed (.leaf x) c) : vertexCost D (.leaf x) c = 0 := by
  simp [vertexCost, h.1]

 theorem edgeCost_le (s : SpeciesTree) (L : ℕ) (c d : s.State) :
    s.edgeCost L c d ≤ L * s.vertices.card :=
  Nat.mul_le_mul_left L (losses_le_card _ _ _)

 theorem reconciliation_cost_bound (s : SpeciesTree) (D L : ℕ)
    (t : Tree) (a : Tree.Assignment s.State t)
    (ha : Tree.Global s.allowed (fun c d => compatible c.val d.val) t a) :
    Tree.cost (vertexCost D) (s.edgeCost L) t a ≤
      t.internal * (D + 2 * (L * s.vertices.card)) := by
  apply Tree.cost_bound (vertexCost D) (s.edgeCost L) s.allowed
    (fun c d => compatible c.val d.val) D (L * s.vertices.card)
    (leaf_cost_zero s D) (fun l r c => vertexCost_le s D (.fork l r) c)
    (edgeCost_le s L) t a
  exact (Tree.global_iff_local (allowed := s.allowed)
    (rel := fun c d => compatible c.val d.val)
    (fun h1 h2 => compatible_trans h1 h2) t a).mp ha

end GDLCount.SpeciesTree
