module

public import SpectralRecovery.Model

set_option autoImplicit false

@[expose] public section

section FunnelsInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Sequence

namespace Funnel

inductive Route where
  | port (side : Bool) (duration : ℝ)
  | fork (probability duration : ℝ) (left right : Route)

def blend (p a b : ℝ) : ℝ := p*a + (1-p)*b

def Route.prob : Route → Bool → ℝ
  | .port b _, x => if b = x then 1 else 0
  | .fork p _ l r, x => blend p (l.prob x) (r.prob x)

def Route.clock (T : Bool → ℝ) : Route → ℝ → Prop
  | .port b s, u => 0 ≤ s ∧ u+s = T b
  | .fork _ s l r, u => 0 ≤ s ∧ l.clock T (u+s) ∧ r.clock T (u+s)

def Route.iid (R : Route) : List Bool → ℝ
  | [] => 1
  | b::w => R.prob b * R.iid w

def Route.independent (R : Route) (n : ℕ) (F : List Bool → ℝ) : ℝ :=
  ((binaryWords n).map (fun w => R.iid w * F w)).sum

variable {X : Type*}

/-- A path is chosen for the locus. Its population kernels are composed
before evaluation of the test on the upstream genealogy. -/
def Route.common (K : ℝ → X → X) (evaluate : X → ℝ) (F : Bool → X) :
    Route → (X → X) → ℝ
  | .port b s, prefixMap => evaluate (prefixMap (K s (F b)))
  | .fork p s l r, prefixMap =>
      blend p (l.common K evaluate F (prefixMap ∘ K s))
        (r.common K evaluate F (prefixMap ∘ K s))

def SemigroupLaw (K : ℝ → X → X) : Prop :=
  ∀ u s, 0 ≤ u → 0 ≤ s → K u ∘ K s = K (u+s)

def ports (b : Bool) : ℝ := if b then 7 else 6

def simple (γ : ℝ) : Route :=
  .fork γ 0 (.port true 7) (.port false 6)

def pulse (γ p : ℝ) : Route :=
  .fork p 0 (simple γ) (simple γ)

def extended (γ p : ℝ) : Route :=
  .fork p 0 (.fork γ 1 (.port true 6) (.port false 5))
    (.fork γ 2 (.port true 5) (.port false 4))

end Funnel

end
end SpectralRecovery

end FunnelsInput

section WitnessInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

namespace Funnel

inductive Vertex where
  | a | b | c | h | root | bc | attachA | attachB | bottom | left | right | x | y
  deriving DecidableEq

open Vertex

def leaves := [a,b,c,h]

def spine (wide : Bool) : List Vertex :=
  if wide then [root,attachA,x,left,bottom,right,y,attachB,bc]
  else [root,attachA,bottom,attachB,bc]

def arcs (wide : Bool) : List (Vertex × Vertex) :=
  [(root,attachA),(root,bc),(bc,attachB),(bc,c),(attachA,a),(attachB,b),(bottom,h)] ++
    if wide then [(attachA,x),(attachB,y),(x,left),(x,right),(y,left),(y,right),
      (left,bottom),(right,bottom)]
    else [(attachA,bottom),(attachB,bottom)]

def age (flat : Bool) : Vertex → ℕ
  | .root => 10
  | .bc => 9
  | .attachA => 8
  | .attachB => 7
  | .y => if flat then 1 else 5
  | .x => if flat then 1 else 4
  | .right => if flat then 1 else 3
  | .left => if flat then 1 else 2
  | .bottom => 1
  | _ => 0

def parents (wide : Bool) (v : Vertex) : ℕ :=
  ((arcs wide).filter (fun e => e.2 == v)).length

def children (wide : Bool) (v : Vertex) : ℕ :=
  ((arcs wide).filter (fun e => e.1 == v)).length

def binary (wide : Bool) (v : Vertex) : Bool :=
  if v == root then parents wide v == 0 && children wide v == 2
  else if leaves.contains v then parents wide v == 1 && children wide v == 0
  else (parents wide v == 2 && children wide v == 1) ||
       (parents wide v == 1 && children wide v == 2)

def ranked (wide flat : Bool) (e : Vertex × Vertex) : Bool :=
  let vs := spine wide ++ leaves
  vs.contains e.1 && vs.contains e.2 && decide (age false e.2 < age false e.1) &&
    decide (age flat e.2 ≤ age flat e.1) &&
    (decide (age flat e.2 < age flat e.1) || parents wide e.2 == 2)

def cycle (wide : Bool) : Bool :=
  let vs := spine wide
  (vs.zip (vs.tail ++ [root])).all (fun e =>
    (arcs wide).contains e || (arcs wide).contains (e.2,e.1))

def level (wide : Bool) : ℕ :=
  ((spine wide).filter (fun v => parents wide v == 2)).length

def check (wide flat : Bool) : Bool :=
  decide (spine wide ++ leaves).Nodup && decide (arcs wide).Nodup &&
  (spine wide ++ leaves).all (binary wide) && (arcs wide).all (ranked wide flat) &&
  cycle wide && (flat || decide ((spine wide).map (age false)).Nodup)

end Funnel

end
end SpectralRecovery

end WitnessInput
