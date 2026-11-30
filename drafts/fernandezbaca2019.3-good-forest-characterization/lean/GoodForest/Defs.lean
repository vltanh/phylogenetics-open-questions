import Mathlib

/-! Pure definitions for the marked-leaf spanning-tree problem. -/
namespace GoodForest

variable {V : Type*}

def Independent (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ¬ G.Adj u v

def Leaf (T : SimpleGraph V) (v : V) : Prop := ∃! w, T.Adj v w

def SpanningTree (G T : SimpleGraph V) : Prop := T ≤ G ∧ T.IsTree

def Core (G : SimpleGraph V) (S B : Set V) : SimpleGraph {v // v ∉ S ∨ v ∈ B} :=
  G.induce {v | v ∉ S ∨ v ∈ B}

noncomputable def internal [Fintype V] (S : Finset V) (T : SimpleGraph V) : Finset V :=
  by classical exact S.filter (fun v => ¬ Leaf T v)

def leafCapable (G : SimpleGraph V) (L : Set V) : Prop :=
  ∃ T, SpanningTree G T ∧ ∀ v ∈ L, Leaf T v

/-- Restrict each marked vertex to one chosen attachment; retain all core edges. -/
def attached (G : SimpleGraph V) (L : Set V) (a : V → V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ L → y = a x) ∧ (y ∈ L → x = a y)
  symm := by intro x y h; exact ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := by intro x h; exact G.loopless x h.1

end GoodForest
