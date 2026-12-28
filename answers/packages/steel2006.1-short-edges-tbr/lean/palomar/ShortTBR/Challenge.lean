module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Group.List

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
@[expose] public noncomputable section
namespace ShortTBR

abbrev Edges := Finset (ℕ × ℕ)
abbrev Pattern (n : ℕ) := Finset (Fin n)

def vertices (n : ℕ) : Finset ℕ := Finset.range (2*n-2)

def adjacent (g : Edges) (a b : ℕ) : Prop := (a,b) ∈ g ∨ (b,a) ∈ g

def Tree (n : ℕ) (g : Edges) : Prop :=
  (∀ e ∈ g, e.1 < e.2 ∧ e.1 ∈ vertices n ∧ e.2 ∈ vertices n) ∧
  (∀ a ∈ vertices n, ∀ b ∈ vertices n, Relation.ReflTransGen (adjacent g) a b) ∧
  g.card + 1 = (vertices n).card ∧
  ∀ i ∈ vertices n, (g.filter (fun e => e.1 = i ∨ e.2 = i)).card = if i < n then 1 else 3

def oneSide (n : ℕ) (g : Edges) (e : ℕ × ℕ) : Pattern n := by
  classical
  exact Finset.univ.filter fun i => Relation.ReflTransGen (adjacent (g.erase e)) e.1 i.val

/-- Both sides of every leaf-labelled split. -/
def splits (n : ℕ) (g : Edges) : Finset (Pattern n) :=
  let h := g.image (oneSide n g)
  h ∪ h.image (fun s => Finset.univ \ s)

def restrictedSplits {n : ℕ} (s : Pattern n) (g : Edges) : Finset (Pattern n) :=
  ((splits n g).image (fun a => a ∩ s)).filter fun a => a.Nonempty ∧ a ≠ s

/-- Distinct topologies sharing a cut with the same two (suppressed) components.
This includes pendant cuts and therefore SPR moves. -/
def TBR (n : ℕ) (g h : Edges) : Prop :=
  Tree n g ∧ Tree n h ∧ splits n g ≠ splits n h ∧
  ∃ s ∈ (splits n g ∩ splits n h),
    restrictedSplits s g = restrictedSplits s h ∧
    restrictedSplits (Finset.univ \ s) g = restrictedSplits (Finset.univ \ s) h

def tipPattern (n : ℕ) (a : Finset ℕ) : Pattern n :=
  Finset.univ.filter fun i => i.val ∈ a

def flips (g : Edges) (a : Finset ℕ) : ℕ := by
  classical
  exact (g.filter fun e => ¬ (e.1 ∈ a ↔ e.2 ∈ a)).card

def score {n : ℕ} (g : Edges) (t : Pattern n) : ℕ :=
  sInf {k : ℕ | ∃ a ⊆ vertices n, tipPattern n a = t ∧ flips g a = k}

/-- Sum out all internal bits from the stationary CFN joint law. -/
def siteMass {n : ℕ} (p : ℝ) (g : Edges) (t : Pattern n) : ℝ := by
  classical
  exact ∑ a ∈ (vertices n).powerset, if tipPattern n a = t then
      (1/2 : ℝ) * p^(flips g a) * (1-p)^(g.card-flips g a) else 0

def difference {n : ℕ} (g h : Edges) (t : Pattern n) : ℝ :=
  (score h t : ℝ) - score g t

def meanGap (n : ℕ) (p : ℝ) (g h : Edges) : ℝ :=
  ∑ t : Pattern n, siteMass p g t * difference g h t

def lossRisk (n m : ℕ) (p : ℝ) (g : Edges) : ℝ := by
  classical
  exact ∑ y : Fin m → Pattern n, if ∃ h, TBR n g h ∧
      (∑ i : Fin m, score h (y i)) ≤ ∑ i : Fin m, score g (y i) then
      ∏ i : Fin m, siteMass p g (y i) else 0

/-- Stationary CFN joint mass when the edges have their own flip probabilities. -/
def weightedSiteMass {n : ℕ} (p : (ℕ × ℕ) → ℝ) (g : Edges) (t : Pattern n) : ℝ := by
  classical
  exact ∑ a ∈ (vertices n).powerset, if tipPattern n a = t then
    (1/2 : ℝ) * ∏ e ∈ g, if (e.1 ∈ a ↔ e.2 ∈ a) then 1-p e else p e
    else 0

def weightedMeanGap (n : ℕ) (p : (ℕ × ℕ) → ℝ) (g h : Edges) : ℝ :=
  ∑ t : Pattern n, weightedSiteMass p g t * difference g h t

def weightedLossRisk (n m : ℕ) (p : (ℕ × ℕ) → ℝ) (g : Edges) : ℝ := by
  classical
  exact ∑ y : Fin m → Pattern n, if ∃ h, TBR n g h ∧
      (∑ i : Fin m, score h (y i)) ≤ ∑ i : Fin m, score g (y i) then
      ∏ i : Fin m, weightedSiteMass p g (y i) else 0

inductive Fitch where
  | zero | one | both
deriving DecidableEq

def single (b : Bool) : Fitch := if b then .one else .zero

def combine : Fitch → Fitch → Fitch
  | .both, x => x
  | x, .both => x
  | x, y => if x = y then x else .both

inductive Fringe where
  | tip (p : ℝ)
  | fork (p : ℝ) (left right : Fringe)

def within (l h : ℝ) : Fringe → Prop
  | .tip p => l ≤ p ∧ p ≤ h
  | .fork p t u => l ≤ p ∧ p ≤ h ∧ within l h t ∧ within l h u

abbrev Law (α : Type) := List (α × ℝ)

def bindLaw {α β : Type} (xs : Law α) (f : α → Law β) : Law β :=
  xs.flatMap (fun row => (f row.1).map (fun y => (y.1, row.2 * y.2)))

def flip (p : ℝ) (b : Bool) : Law Bool := [(b,1-p),(!b,p)]

def outcome : Fringe → Bool → Law Fitch
  | .tip p, b => (flip p b).map (fun y => (single y.1, y.2))
  | .fork p t u, b => bindLaw (flip p b) (fun z =>
      bindLaw (outcome t z) (fun x => (outcome u z).map (fun y => (combine x y.1, y.2))))

def mass {α : Type} (xs : Law α) (f : α → Bool) : ℝ :=
  (xs.map (fun y => if f y.1 then y.2 else 0)).sum

def ambiguous (t : Fringe) : ℝ := mass (outcome t false) (fun x => decide (x = Fitch.both))
def wrong (t : Fringe) : ℝ := mass (outcome t false) (fun x => decide (x = Fitch.one))
def present (t : Fringe) : ℝ := 1 - ambiguous t
def bias (t : Fringe) : ℝ := 1 - 2 * wrong t / present t

open Finset
open scoped Classical

def E {α : Type} (xs : Law α) (f : α → ℝ) := (xs.map fun y => f y.1 * y.2).sum

def delta (t : Fringe) := present t - 2*wrong t

/-- A side of a cut, read from the original attachment to the new one.
A step records the fringe at the current vertex and the probability on
the next edge. The terminal pair separates the target edge from its sister. -/
inductive Route
  | tip
  | pair (sister target : Fringe)
  | step (side : Fringe) (q : ℝ) (rest : Route)

def Route.moved : Route → Prop
  | .step .. => True
  | _ => False

def Route.branching : Route → Prop
  | .tip => False
  | _ => True

def Route.valid (u P : ℝ) : Route → Prop
  | .tip => True
  | .pair a b => within u P a ∧ within u P b
  | .step t q v => within u P t ∧ u ≤ q ∧ q ≤ P ∧ v.branching ∧ v.valid u P

def Route.original (p : ℝ) : Route → Fringe
  | .tip => .tip p
  | .pair a b => .fork p a b
  | .step t q v => .fork p t (v.original q)

def Route.parity : Route → ℝ
  | .step _ q v => q+(1-2*q)*v.parity
  | _ => 0

abbrev Both := Fitch × Fitch

/-- The incoming accumulator summarizes the passed fringes. Both
attachment messages are computed from the same draw. -/
def draw : Route → Bool → Fitch → Law Both
  | .tip,b,_ => [((single b,single b),1)]
  | .pair a c,b,x => bindLaw (outcome a b) (fun y =>
      (outcome c b).map (fun w => ((combine y w.1,combine (combine x y) w.1),w.2)))
  | .step t q v,b,x => bindLaw (outcome t b) (fun y =>
      bindLaw (flip q b) (fun r =>
        (draw v r (combine x y)).map fun w => ((combine y w.1.1,w.1.2),w.2)))

structure Cut where
  q : ℝ
  left : Route
  right : Route

def Cut.valid (c : Cut) (u P : ℝ) :=
  u ≤ c.q ∧ c.q ≤ P ∧ c.left.valid u P ∧ c.right.valid u P ∧
    (c.left.moved ∨ c.right.moved)

def Cut.parity (c : Cut) := c.left.parity+c.right.parity-2*c.left.parity*c.right.parity

def conflict (x y : Fitch) : ℝ :=
  if x ≠ .both ∧ y ≠ .both ∧ x ≠ y then 1 else 0

def change (a b : Both) := conflict a.2 b.2 - conflict a.1 b.1

def joint (c : Cut) (b : Bool) : Law (Both × Both) :=
  bindLaw (draw c.left false .both) (fun a =>
    (draw c.right b .both).map fun z => ((a,z.1),z.2))

def scores (c : Cut) : Law ℝ :=
  bindLaw (flip c.q false) (fun b =>
    (joint c b).map fun z => (change z.1.1 z.1.2,z.2))

def replicateLaw (xs : Law ℝ) : ℕ → Law ℝ
  | 0 => [(0,1)]
  | m+1 => bindLaw (replicateLaw xs m) fun d => xs.map fun y => (d+y.1,y.2)

def risk (c : Cut) (m : ℕ) :=
  E (replicateLaw (scores c) m) fun x => if x ≤ 0 then 1 else 0

def Represents {n : ℕ} (w : Pattern n → ℝ) (g h : Edges) (c : Cut) :=
  ∀ f : ℝ → ℝ, ∑ t : Pattern n, w t*f (difference g h t) = E (scores c) f

def Neighborhood {n : ℕ} (w : Pattern n → ℝ) (g : Edges) (u P : ℝ) :=
  ∃ H : Finset Edges, H.card ≤ (2*n)^3 ∧
    (∀ h, TBR n g h → ∃ k ∈ H, ∀ t : Pattern n, score h t = score k t) ∧
    ∀ k ∈ H, ∃ c, Cut.valid c u P ∧ Represents w g k c

abbrev Pt := ℝ × ℝ

def mixR (w a b : ℝ) := w*a+(1-w)*b
def mix (w : ℝ) (a b : Pt) : Pt := (mixR w a.1 b.1,mixR w a.2 b.2)
def msg (a : Fringe) : Pt := (present a,delta a)
def attach (a b : Pt) : Pt :=
  (a.1+b.1-3*a.1*b.1/2+a.2*b.2/2,a.2+b.2-(a.1*b.2+a.2*b.1)/2)
def send (h : ℝ) (a : Pt) : Pt := (a.1,h*a.2)
def tag (a b : Pt) : Pt :=
  ((1-b.1/2)*a.1+b.2*(1-a.2/2),b.1+(1-3*b.1/2)*a.2+b.2*a.1/2)
def crossTag (h : ℝ) (a : Pt) : Pt := (a.1/h,a.2)
def scalar (a : Pt) (b : ℝ) := a.1-b*a.2
def cost (h : ℝ) (a b : Pt) := a.1*b.1-h*a.2*b.2

/-- Moments of a component along the attachment path. The last two
functions take an incoming local message and a signed pair, respectively. -/
structure Trace where
  old : Pt
  massAt : Pt → ℝ
  signedAt : Pt → ℝ

def Trace.final (t : Trace) : Pt := (t.massAt (0,0),t.signedAt (0,0))

def leafTrace : Trace := ⟨(1,1),fun _ => 1,fun _ => 1⟩

def atEnd (a b : Pt) : Trace :=
  ⟨attach a b,fun x => (attach (attach x a) b).1,fun x => (tag (tag x a) b).1⟩

def advance (h : ℝ) (a : Pt) (v : Trace) : Trace :=
  ⟨attach a (send h v.old),fun x => v.massAt (send h (attach x a)),
    fun x => h*v.signedAt (crossTag h (tag x a))⟩

def traceOf : Route → Trace
  | .tip => leafTrace
  | .pair a b => atEnd (msg a) (msg b)
  | .step a q v => advance (1-2*q) (msg a) (traceOf v)

def corr (y : ℝ) := (2*y^2+6*y+3)/(2*(y^2+4*y+2))
def low (y : ℝ) := y/(1+y)
def base (y : ℝ) := 2*(y+1)^2/(2*y^2+6*y+3)
def fixed (y : ℝ) := base y * low y
def slope (y : ℝ) := (4*y^3+24*y^2+28*y+9)/(2*(2*y+1)*(y^2+4*y+2))

def vertex (y : ℝ) (a : Pt) :=
  a = (base y,fixed y) ∨ a = (base y,base y*corr y) ∨ a = (1,corr y)

def oldCorner (y : ℝ) (a : Pt) :=
  ∃ u v, vertex y u ∧ vertex y v ∧ a = attach u v

def mixTrace (w : ℝ) (t u : Trace) : Trace :=
  ⟨mix w t.old u.old,fun x => mixR w (t.massAt x) (u.massAt x),
    fun x => mixR w (t.signedAt x) (u.signedAt x)⟩

def Route.dist : Route → ℕ
  | .step _ _ r => r.dist + 1
  | _ => 0

inductive Word (y : ℝ) : ℕ → Trace → Prop
  | last {a b : Pt} (u : vertex y a) (v : vertex y b) : Word y 0 (atEnd a b)
  | cons {k : ℕ} {a : Pt} {t : Trace} (u : vertex y a) (v : Word y k t) :
      Word y (k+1) (advance (corr y) a t)

def premium (t : Trace) (b : ℝ) := scalar t.final b - scalar t.old b

def BlendTrace (f : Trace → ℝ) :=
  ∀ w a b, f (mixTrace w a b) = mixR w (f a) (f b)

def ShortTests (y : ℝ) :=
  ∀ k t, 2 ≤ k → k ≤ 5 → Word y k t →
    ∀ b, b = low y ∨ b = corr y → 0 < premium t b

def ceilingM (y : ℝ) := (1/corr y)^2
def offset (y : ℝ) := 17*(1/corr y-1)/8
def floorJ (y : ℝ) := base y+(1-corr y)*(fixed y)^2/4
def localV (y : ℝ) (a : Pt) :=
  a = (1/2,corr y*low y/2) ∨ a = (1/2,corr y/2) ∨
  a = (base y,corr y*fixed y) ∨ a = (1,corr y*corr y) ∨ a = (1,corr y)
def signedV (y : ℝ) (a : Pt) :=
  a = (0,0) ∨ a = (offset y,0) ∨ a = (ceilingM y,ceilingM y-offset y) ∨
  a = (ceilingM y,3/2) ∨ a = (0,3/2)

def localBox (y : ℝ) (a : Pt) :=
  1/2 ≤ a.1 ∧ a.1 ≤ 1 ∧ a.2 ≤ corr y*a.1 ∧ corr y*low y*a.1 ≤ a.2 ∧
    corr y*fixed y + corr y*slope y*(a.1-base y) ≤ a.2

def signedBox (y : ℝ) (a : Pt) :=
  0 ≤ a.1 ∧ a.1 ≤ ceilingM y ∧ 0 ≤ a.2 ∧ a.2 ≤ 3/2 ∧ a.1-offset y ≤ a.2

/-- Vertex inequalities for a single value of the common correlation. -/
structure Tests (y : ℝ) : Prop where
  small : ShortTests y
  width : 0 ≤ offset y ∧ offset y ≤ ceilingM y
  initial : ∀ g, vertex y g → localBox y (send (corr y) g) ∧ signedBox y g.swap
  step : ∀ a g, localV y a → vertex y g → localBox y (send (corr y) (attach a g))
  finish : ∀ a g t, localV y a → vertex y g → vertex y t →
    floorJ y ≤ (attach (attach a g) t).1
  track : ∀ a g, signedV y a → vertex y g → signedBox y (tag (crossTag (corr y) a) g)
  last : ∀ a g, signedV y a → vertex y g →
    0 ≤ (tag a g).1 ∧ (tag a g).1 ≤ 3-2*corr y
  far : ∀ u b, oldCorner y u → (b = low y ∨ b = corr y) →
    scalar u b < floorJ y-b*((3-2*corr y)*(corr y)^6)
  pair : ∀ u v, oldCorner y u → oldCorner y v →
    cost (corr y) u v < floorJ y ^ 2 * (1-low y^2 / corr y)

def Safe (y : ℝ) := (corr y)^2 ≤ 2*low y-(low y)^2

def Region (p : ℝ) := ∃ x : ℝ, 0 < x ∧ x < 1 ∧
  (1-2*p)*(4-2*x^2) = 3-x^2 ∧ (1-2*p)^2 ≤ 2*x-x^2

def perfect (p : ℝ) : ℕ → Fringe
  | 0 => .tip p
  | n+1 => .fork p (perfect p n) (perfect p n)

def witness (p : ℝ) (n : ℕ) : Cut :=
  ⟨p,.step (perfect p n) p (.pair (perfect p n) (.tip p)),.tip⟩

def sn (p : ℝ) (n : ℕ) := present (perfect p n)
def dn (p : ℝ) (n : ℕ) := delta (perfect p n)

end ShortTBR

namespace ShortTBRChallenge
open ShortTBR Finset
open scoped Classical

theorem pointwise_change (a b : Both) :
    change a b = -1 ∨ change a b = 0 ∨ change a b = 1 := by
  sorry

theorem short_edges (c : Cut) (u P : ℝ)
    (hu : 0 < u) (scale : 96*P^2 ≤ u) (v : c.valid u P) (m : ℕ) :
    c.parity/2 ≤ E (scores c) id ∧ u/2 ≤ E (scores c) id ∧
    risk c m ≤ Real.exp (-(m : ℝ)*(c.parity/8)) ∧
    risk c m ≤ Real.exp (-(m : ℝ)*(u/8)) := by
  sorry

theorem equal_graph (n m : ℕ) (hn : 4 ≤ n) (g : Edges) (p : ℝ) (hp : 0 < p)
    (hs : p ≤ 1/96) (v : Neighborhood (siteMass (n := n) p g) g p p) :
    (∀ h, TBR n g h → (∀ t : Pattern n, |difference g h t| ≤ 1) ∧ p/2 ≤ meanGap n p g h) ∧
    lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(p/8)) := by
  sorry

theorem unequal_graph (n m : ℕ) (g : Edges) (f : (ℕ × ℕ) → ℝ)
    (u P : ℝ) (hu : 0 < u) (hp : u ≤ P) (scale : 96*P^2 ≤ u)
    (hr : ∀ e ∈ g, u ≤ f e ∧ f e ≤ P)
    (v : Neighborhood (weightedSiteMass (n := n) f g) g u P) :
    (∀ h, TBR n g h → u/2 ≤ weightedMeanGap n f g h) ∧
    weightedLossRisk n m f g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(u/8)) := by
  sorry

theorem path_identity (p : ℝ) (hp : p < 1/2) (c : Cut) (v : c.valid p p) :
    2*E (scores c) id =
    cost (1-2*p) (traceOf c.left).final (traceOf c.right).final -
    cost (1-2*p) (traceOf c.left).old (traceOf c.right).old := by
  sorry

theorem word_min (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (r : Route)
    (v : r.valid p p) (m : r.branching) (f : Trace → ℝ) (hf : BlendTrace f) :
    ∃ t, Word y r.dist t ∧ f t ≤ f (traceOf r) := by
  sorry

theorem strict_gap (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y)
    (test : Tests y) (c : Cut) (v : c.valid p p) : 0 < E (scores c) id := by
  sorry

theorem strict_graph (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y)
    (test : Tests y) (n : ℕ) (g h : Edges) (k : TBR n g h)
    (v : Neighborhood (siteMass (n := n) p g) g p p) : 0 < meanGap n p g h := by
  sorry

theorem witness_gap {p : ℝ} (_hp : 0 < p) (hp' : p < 1/2) (n : ℕ) :
    E (scores (witness p n)) id = (1-2*p)/4 *
      (2*sn p n*dn p n - (dn p n)^2 - ((1-2*p)*sn p n)^2) := by
  sorry

theorem transition (cert : ∀ y : ℝ, 5/9 ≤ y → Tests y) :
    ∃ p₀ : ℝ, 116412549225/10^12 < p₀ ∧ p₀ < 116412549226/10^12 ∧
    (∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ c : Cut, c.valid p p → 0 < E (scores c) id) ∧
    (∀ p : ℝ, p₀ < p → p < 1/2 → ∃ n, E (scores (witness p n)) id < 0) := by
  sorry

theorem site_tail (p μ : ℝ) (hp : 0 < p) (h : p < 1/2)
    (l : 0 < μ) (u : μ < 1) (c : Cut) (v : c.valid p p) (g : μ ≤ E (scores c) id) (m : ℕ) :
    risk c m ≤ Real.exp (-(m : ℝ)*(μ^2/2)) := by
  sorry

theorem graph_tail (p μ : ℝ) (hp : 0 < p) (h : p < 1/2)
    (l : 0 < μ) (u : μ < 1) (gaps : ∀ c : Cut, c.valid p p → μ ≤ E (scores c) id)
    (n m : ℕ) (hn : 4 ≤ n) (g : Edges) (v : Neighborhood (siteMass (n := n) p g) g p p) :
    lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(μ^2/2)) := by
  sorry

theorem uniform_gap (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y)
    (h : (corr y)^2 < 2*low y-(low y)^2) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧
      (∀ c : Cut, c.valid p p → μ ≤ E (scores c) id ∧
        ∀ m, risk c m ≤ Real.exp (-(m:ℝ)*(μ^2/2))) ∧
      (∀ n m : ℕ, 4 ≤ n → ∀ g, Neighborhood (siteMass (n := n) p g) g p p →
        lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(μ^2/2))) := by
  sorry

theorem counterexample (p : ℝ) (hp : 0 < p) (h : p < 1/2) (bad : ¬ Region p) :
    ∃ n, (witness p n).valid p p ∧ E (scores (witness p n)) id < 0 := by
  sorry

end ShortTBRChallenge
