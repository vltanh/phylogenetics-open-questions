module

public import TriangleCoordinates.NetworkDefs

@[expose] public section
namespace TriangleCoordinates

noncomputable section

/-- A rooted tree of cycle constraints. The join constructor places
independent components together. -/
inductive Plan (I E : Type) where
  | tip (i : I)
  | link (p q : Plan I E) (e : E) (childPort : Port)
  | join (p q : Plan I E)

def root {I E : Type} : Plan I E → I
  | .tip i => i
  | .link p _ _ _ => root p
  | .join p _ => root p

def inside {I E : Type} : Plan I E → I → Prop
  | .tip i, j => i = j
  | .link p q _ _, j => inside p j ∨ inside q j
  | .join p q, j => inside p j ∨ inside q j

def used {I E : Type} : Plan I E → E → Prop
  | .tip _, _ => False
  | .link p q e _, f => used p f ∨ used q f ∨ e = f
  | .join p q, f => used p f ∨ used q f

def treePlan {I E : Type} (w : Wiring I E) : Plan I E → Prop
  | .tip _ => True
  | .link p q e t => treePlan w p ∧ treePlan w q ∧
    (∀ i, inside p i → ¬ inside q i) ∧
    (w.first e).1 = root p ∧ w.second e = some (root q,t)
  | .join p q => treePlan w p ∧ treePlan w q ∧ (∀ i, inside p i → ¬ inside q i)

def covers {I E : Type} (w : Wiring I E) (p : Plan I E) : Prop :=
  treePlan w p ∧ (∀ i, inside p i) ∧ ∀ e, w.second e ≠ none → used p e

def signal {I E : Type} (s : Search I E) (i : I) (t : Port) (r : ℝ) : ℝ :=
  gain (liftCore (s.shape i) r) t

def localTest {I E : Type} (w : Wiring I E) (s : Search I E) (i : I) (r : ℝ) : Prop :=
  admissible (s.shape i) r ∧ ∀ e, (w.first e).1 = i → w.second e = none →
    0 < s.weight e ∧ s.weight e < signal s i (w.first e).2 r

def fits {I E : Type} (w : Wiring I E) (s : Search I E) (p : Plan I E) (x : I → ℝ) : Prop :=
  (∀ i, inside p i → localTest w s i (x i)) ∧
    ∀ e, used p e → 0 < s.weight e ∧ s.weight e < capacity w (candidate s x) e

/-- Bottom-up feasibility at a fixed root radius. -/
def passes {I E : Type} (w : Wiring I E) (s : Search I E) : Plan I E → ℝ → Prop
  | .tip i, r => localTest w s i r
  | .link p q e t, r => passes w s p r ∧ 0 < s.weight e ∧
    s.weight e < signal s (root p) (w.first e).2 r *
      message (passes w s q) (signal s (root q) t)
  | .join p q, r => passes w s p r ∧ ∃ z, passes w s q z

end

end TriangleCoordinates
