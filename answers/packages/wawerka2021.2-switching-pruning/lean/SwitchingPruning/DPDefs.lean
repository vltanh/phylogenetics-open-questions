module

public import SwitchingPruning.ScenarioDefs

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

def optimum (P : ℕ → Prop) : Option ℕ := by
  classical
  exact if h : ∃ n, P n then some (Nat.find h) else none

variable {V : Type*}

def Exact (E : V → V → Prop) (c : V → V → ℕ) (g : Gene V) (u : V) (n : ℕ) : Prop :=
  ∃ t : Trace V, t.gene = g ∧ t.legal E ∧ t.top = u ∧ t.cost c = n

def Down (E : V → V → Prop) (c : V → V → ℕ) (g : Gene V) (u : V) (n : ℕ) : Prop :=
  ∃ xs, ∃ t : Trace V, t.gene = g ∧ t.legal E ∧ Route E u xs t.top ∧ transit c u xs + t.cost c = n

def Score (E : V → V → Prop) (c : V → V → ℕ) (g : Gene V) (n : ℕ) : Prop :=
  ∃ t : Trace V, t.gene = g ∧ t.legal E ∧ t.cost c = n

def Via (E : V → V → Prop) (c : V → V → ℕ) (g : Gene V) (u : V)
    (x : Option V) (n : ℕ) : Prop :=
  ∃ xs, ∃ t : Trace V, t.gene = g ∧ t.legal E ∧ Route E u xs t.top ∧ xs.head? = x ∧ fee c xs + t.cost c = n

structure Row (V : Type*) where
  here : V → Option ℕ
  below : V → Option ℕ

def semantic (E : V → V → Prop) (c : V → V → ℕ) (g : Gene V) : Row V :=
  ⟨fun u => optimum (Exact E c g u), fun u => optimum (Down E c g u)⟩

end

section
variable {V : Type*}

def moves (children : V → List V) (u : V) : List (Option V) :=
  none :: (children u).map some

def advance (r : Row V) (u : V) : Option V → Option ℕ
  | none => r.here u
  | some v => (r.below v).map (1 + ·)

def belowStep (children : V → List V) (c : V → V → ℕ) (here : V → Option ℕ)
    (u : V) (below : V → Option ℕ) : Option ℕ :=
  ((here u).toList ++ (children u).filterMap (fun v => (below v).map (c u v + ·))).min?

variable [DecidableEq V]

def forkStep (children : V → List V) (a b : Row V) (u : V) : Option ℕ :=
  let m := moves children u
  ((m ×ˢ m).filterMap fun (x, y) =>
    if x = none ∨ y = none ∨ x ≠ y then
      (advance a u x).bind fun i => (advance b u y).map (i + ·)
    else none).min?

def Ordered (E : V → V → Prop) : List V → Prop
  | [] => True
  | u :: xs => (∀ v, E u v → v ∈ xs) ∧ Ordered E xs

def sweep {A : Type*} (init : A) (step : V → (V → A) → A) : List V → V → A
  | [] => fun _ => init
  | u :: xs =>
    let prev := sweep init step xs
    let val := step u prev
    fun v => if v = u then val else prev v

def makeRow (children : V → List V) (c : V → V → ℕ) (order : List V)
    (f : V → Option ℕ) : Row V :=
  let here := sweep none (fun u _ => f u) order
  ⟨here, sweep none (belowStep children c here) order⟩

def table (children : V → List V) (c : V → V → ℕ) (order : List V) : Gene V → Row V
  | .tip x => makeRow children c order (fun u => if x = u then some 0 else none)
  | .fork g h =>
    makeRow children c order (forkStep children (table children c order g) (table children c order h))

def value (children : V → List V) (c : V → V → ℕ) (order : List V) (g : Gene V) : Option ℕ :=
  (order.filterMap (table children c order g).here).min?

structure Input (V : Type*) where
  root : V
  taxa : List V
  children : V → List V
  parents : V → List V
  order : List V

def Input.fits (N : RankedNetwork V) (L : Set V) (i : Input V) : Prop :=
  i.root = N.root ∧ (∀ l, l ∈ i.taxa ↔ l ∈ L) ∧
  (∀ u v, v ∈ i.children u ↔ N.arc u v) ∧ (∀ u v, u ∈ i.parents v ↔ N.arc u v) ∧
  (∀ u, u ∈ i.order) ∧ Ordered N.arc i.order ∧ Ordered (fun v u => N.arc u v) i.order.reverse

def reachable (i : Input V) (permit : V → V → Bool) : V → Bool :=
  sweep false (fun v prev => decide (v = i.root) ||
    (i.parents v).any (fun u => permit u v && prev u)) i.order.reverse

def singleChild (i : Input V) (u v : V) : ℕ :=
  let ok := reachable i fun a b => decide (a = u → b = v)
  if i.taxa.all ok then 0 else 1

def charges (i : Input V) : V → V → ℕ :=
  sweep (fun _ => 0) (fun u _ => sweep 0 (fun v _ => singleChild i u v) (i.children u)) i.order

def run (i : Input V) (g : Gene V) : Option ℤ :=
  (value i.children (charges i) i.order g).map fun m => (m : ℤ) - g.edges

def accept (c : V → V → ℕ) (t : Trace V) (u v : V) : Bool :=
  (t.used.all fun (a, b) => decide (b = v → a = u)) &&
  (t.inside.all fun (a, b) => decide (a = u → c a b = 0 → v = b))

def certify (i : Input V) (t : Trace V) : Bool :=
  let ok := reachable i (accept (charges i) t)
  i.taxa.all ok

end

end SwitchingPruning
