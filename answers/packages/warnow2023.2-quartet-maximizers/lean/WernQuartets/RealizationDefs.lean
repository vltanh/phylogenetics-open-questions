module
public import WernQuartets.Rules
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets.Cherry
open scoped Classical

def Boundary {V : Type} (G : SimpleGraph V) (f : V → Bool) : Prop :=
  ∀ x y z w, G.Adj x y → G.Adj z w → f x ≠ f y → f z ≠ f w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

def Cut {V : Type} (G : SimpleGraph V) (x y z w : V) : Prop :=
  ∃ f, Boundary G f ∧ f x = f y ∧ f z = f w ∧ f x ≠ f z

structure Realization {α : Type} [Fintype α] (R : Rule α) (V : Type) [Fintype V] where
  graph : SimpleGraph V
  leaf : α ↪ V
  connected : graph.Connected
  count : Fintype.card V = 2 * Fintype.card α - 2
  tips : ∀ a, (graph.neighborSet (leaf a)).ncard = 1
  forks : ∀ v, v ∉ Set.range leaf → (graph.neighborSet v).ncard = 3
  cuts : ∀ a b c d, Apart a b c d → R a b c d → Cut graph (leaf a) (leaf b) (leaf c) (leaf d)

def attach {V : Type} (G : SimpleGraph V) (v : V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr _ => x = v
    | .inr _, .inl y => y = v
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact G.symm.symm _ _ h
    all_goals exact h
  loopless := by
    constructor
    rintro (x|x) h
    · exact G.loopless.irrefl x h
    · exact h

def replaceTip {α V : Type} (a b : α) (l : {x : α // x ≠ a} ↪ V) (x : α) : V ⊕ Bool :=
  if h : x = a then .inr true else if x = b then .inr false else .inl (l ⟨x,h⟩)

def collapse {α : Type} (a b : α) (ne : a ≠ b) (x : α) : {x : α // x ≠ a} :=
  if h : x = a then ⟨b,ne.symm⟩ else ⟨x,h⟩

end WernQuartets.Cherry
