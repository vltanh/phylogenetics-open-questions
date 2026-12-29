module

public import SwitchingPruning.BranchDefs

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

variable {V : Type*}

inductive Gene (V : Type*)
  | tip (label : V)
  | fork (left right : Gene V)

def Gene.labels (L : Set V) : Gene V → Prop
  | .tip x => x ∈ L
  | .fork a b => a.labels L ∧ b.labels L

def Gene.edges : Gene V → ℕ
  | .tip _ => 0
  | .fork a b => 2 + a.edges + b.edges

/-- Vertices after the start, including the destination for a nonempty path. -/
def Route (E : V → V → Prop) : V → List V → V → Prop
  | u, [], w => u = w
  | u, v :: xs, w => E u v ∧ Route E v xs w

def Pairs : V → List V → List (V × V)
  | _, [] => []
  | u, v :: xs => (u, v) :: Pairs v xs

def Split (x y : Option V) : Prop := x = none ∨ y = none ∨ x ≠ y

def LCA {N : RankedNetwork V} (p : Switching N) (u v w : V) : Prop :=
  Walk p.arc u v ∧ Walk p.arc u w ∧
    ∀ z, Walk p.arc z v → Walk p.arc z w → Walk p.arc z u

/-- A trace omits the common stem above the image of the gene root. -/
inductive Trace (V : Type*)
  | tip (label : V)
  | fork (atNode : V) (xs : List V) (a : Trace V) (ys : List V) (b : Trace V)

def Trace.gene : Trace V → Gene V
  | .tip x => .tip x
  | .fork _ _ a _ b => .fork a.gene b.gene

def Trace.top : Trace V → V
  | .tip x => x
  | .fork u _ _ _ _ => u

def Trace.legal (E : V → V → Prop) : Trace V → Prop
  | .tip _ => True
  | .fork u xs a ys b => a.legal E ∧ b.legal E ∧
      Route E u xs a.top ∧ Route E u ys b.top ∧ Split xs.head? ys.head?

def Trace.used : Trace V → List (V × V)
  | .tip _ => []
  | .fork u xs a ys b => Pairs u xs ++ Pairs u ys ++ a.used ++ b.used

def Trace.inside : Trace V → List (V × V)
  | .tip _ => []
  | .fork u xs a ys b => (Pairs u xs).tail ++ (Pairs u ys).tail ++ a.inside ++ b.inside

def transit (c : V → V → ℕ) : V → List V → ℕ
  | _, [] => 0
  | u, v :: xs => c u v + transit c v xs

def fee (c : V → V → ℕ) : List V → ℕ
  | [] => 0
  | v :: xs => 1 + transit c v xs

def Trace.cost (c : V → V → ℕ) : Trace V → ℕ
  | .tip _ => 0
  | .fork _ xs a ys b => fee c xs + a.cost c + (fee c ys + b.cost c)

def compressed {N : RankedNetwork V} (p : Switching N) (L : Set V) (xs : List V) : ℕ := by
  classical
  exact (xs.filter fun u => decide (Retained p L u)).length

def Trace.display {N : RankedNetwork V} (p : Switching N) (L : Set V) : Trace V → ℕ
  | .tip _ => 0
  | .fork _ xs a ys b =>
      compressed p L xs + a.display p L + (compressed p L ys + b.display p L)

def Trace.budget (N : RankedNetwork V) (L : Set V) (t : Trace V) : ℤ :=
  (t.cost (flag N L) : ℤ) - t.gene.edges

def Trace.dc {N : RankedNetwork V} (p : Switching N) (L : Set V) (t : Trace V) : ℤ :=
  (t.display p L : ℤ) - t.gene.edges

def Trace.tightArc (N : RankedNetwork V) (L : Set V) (t : Trace V) (u v : V) : Prop :=
  N.arc u v ∧ (∀ a, (a, v) ∈ t.used → a = u) ∧
    ∀ w, (u, w) ∈ t.inside → flag N L u w = 0 → v = w

end

end SwitchingPruning
