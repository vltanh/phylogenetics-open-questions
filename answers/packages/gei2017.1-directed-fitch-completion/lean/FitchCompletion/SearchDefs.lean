module

public import FitchCompletion.ForestDefs

@[expose] public section

namespace FitchCompletion

variable {V : Type}

def Closed (R : Digraph V) : Prop :=
  (∀ x, R x x) ∧ (∀ x y z, R x y → R y z → R x z)

def conflict (R : Digraph V) (p : V × V) : Prop :=
  ¬ R p.1 p.2 ∧ ¬ R p.2 p.1 ∧ ∃ a, R a p.1 ∧ R a p.2

open scoped Classical in
def search [Fintype V] (G : Digraph V) (k : ℕ) : ℕ → Digraph V → Prop
  | 0, _ => False
  | t+1, R =>
    deletions G (nonarcs R) ≤ k ∧
    if h : ∃ p, conflict R p then
      let p := Classical.choose h
      search G k t (coarsen R p.1 p.2) ∨ search G k t (coarsen R p.2 p.1)
    else True

end FitchCompletion
