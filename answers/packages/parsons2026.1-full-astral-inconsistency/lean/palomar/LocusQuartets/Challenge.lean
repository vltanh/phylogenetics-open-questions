module

public import Mathlib

/-!
# ASTRAL-Pro with correct tags

Ranked ancestral trees give the counts with two unchosen sisters. The
Boolean flag selects per-locus classes for true and individual accepted
choices for false. Probability laws refer to single-family score
differences under the proposal experiment. Arbitrary continuations on
unexposed events are allowed. The library derives the projected kernels
from slot, pair and genealogy calculations. Applying them to a complete
continuous DLCoal history uses the argument of the paper.

The score limits force the wrong optimum on six species. An explicit
coupling realizes all marginal laws. The single-birth sign and the
quadratic bound give recovery on short trees. For the critical lengths,
the hypotheses describe reuse of histories on root extensions, singleton
exchange and the joint family law at equality. The conclusions identify
the crossings, their order, the optima and the limiting tie behavior.
-/

set_option autoImplicit false

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LocusQuartets.Root

/-- An integer mask represents the set of root lineages at its nonzero bits. -/
def size (m : ℕ) : ℕ :=
  (List.range (m.log2 + 1)).countP m.testBit

/-- Exactly one orientation of each partition into two nonempty parts.
The smaller mask comes first. -/
def cuts (m : ℕ) : List (ℕ × ℕ) :=
  (List.range ((m+1)/2)).filterMap fun a =>
    let b := m - a
    if a != 0 && (a ||| b) == m then some (a,b) else none

/-- The last merger joins the two children. Before it, each child has one
fewer mergers than leaves and these sequences may be interleaved. -/
def shuffles (a b : ℕ) : ℕ :=
  Nat.choose (size a + size b - 2) (size a - 1)

inductive Tree where
  | leaf (lineage : ℕ)
  | join (left right : Tree)

def Tree.mask : Tree → ℕ
  | .leaf i => i
  | .join l r => l.mask ||| r.mask

/-- Multiplicity counts the rankings of all the internal vertices. -/
abbrev History := ℕ × Tree

def graft (a b : ℕ) (l r : History) : History :=
  (shuffles a b * l.1 * r.1, .join l.2 r.2)

/-- Kingman histories with at most `depth` mergers along any leaf path,
grouped by rooted tree. Each ranking has the same probability. -/
def histories : ℕ → ℕ → List History
  | 0, m => if size m == 1 then [(1, .leaf m)] else []
  | d+1, m => if size m == 1 then [(1, .leaf m)] else
      (cuts m).flatMap fun (a,b) =>
        (histories d a).flatMap fun l => (histories d b).map (graft a b l)

/-- The masks give the carriers of the four focal marks. A carrier supplies
one copy of each mark it bears. The directed relation records conflicts
between a daughter in the first group of lineages and an unmarked mother
in the second. A repeated focal color across the two sides conflicts. -/
structure Pattern where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  hidden : ℕ → ℕ → Bool

def present (m s : ℕ) : ℕ := if m &&& s == 0 then 0 else 1

def colors (p : Pattern) (m : ℕ) : ℕ :=
  present m p.x + present m p.y + present m p.z + present m p.w

/-- Choices of one marked copy from each represented species. -/
def choices (p : Pattern) (m : ℕ) : ℕ :=
  max 1 (size (m &&& p.x)) * max 1 (size (m &&& p.y)) *
  max 1 (size (m &&& p.z)) * max 1 (size (m &&& p.w))

/-- A speciation has disjoint focal colors and no hidden paralog pair. -/
def spec (p : Pattern) (a b : ℕ) : Bool :=
  colors p (a ||| b) == colors p a + colors p b &&
    !(p.hidden a b || p.hidden b a)

inductive Split where
  | xy | xz | xw
  deriving DecidableEq, BEq

/-- The two colors on one side of an anchor determine the split.
Testing membership of a pair or its complement gives the same result. -/
def pairing (p : Pattern) (m : ℕ) : Split :=
  if present m p.x == present m p.y then .xy
  else if present m p.x == present m p.z then .xz else .xw

/-- Balanced anchors use two colors on each side. An ingroup triple
uses a pair and a singleton with one eligible outside color. -/
def accepts (p : Pattern) (s : Split) (a b e : ℕ) : Bool :=
  let i := colors p a
  let j := colors p b
  (i == 2 && (j == 2 || (j == 1 && e == 1)) && pairing p a == s) ||
    (j == 2 && i == 1 && e == 1 && pairing p b == s)

/-- Eligible outside lineages lie in sibling subtrees at speciation
ancestors. Their colors are disjoint from those below the current vertex
and from each other across distinct such siblings. `e` counts their
colors and `w` counts choices of a mark in each. An agglomerated vote
counts the anchor once. Exclusion alone counts all its copy choices. -/
def score (p : Pattern) (agg : Bool) (s : Split) : Tree → ℕ → ℕ → ℕ
  | .leaf _, _, _ => 0
  | .join l r, e, w =>
    let a := l.mask
    let b := r.mask
    if spec p a b then
      let i := colors p a
      let j := colors p b
      let v := if accepts p s a b e then
        if agg then 1 else w * choices p a * choices p b
        else 0
      v + score p agg s l (e+j) (w * choices p b) +
        score p agg s r (e+i) (w * choices p a)
    else score p agg s l e w + score p agg s r e w

/-- The number of leaves minus one bounds the number of mergers per path. -/
def count (m : ℕ) : ℕ :=
  ((histories (size m - 1) m).map Prod.fst).sum

def votes (p : Pattern) (agg : Bool) (s : Split) (m : ℕ) : ℕ :=
  ((histories (size m - 1) m).map
    (fun t => t.1 * score p agg s t.2 0 1)).sum

/-- The low bits are the focal mother and daughter in each duplicated
block, followed by the singleton marks. Bits 6 and 7 are the unmarked
sister mothers in the respective duplicated blocks. -/
def doubles : Pattern :=
  ⟨3,12,16,32, fun a b =>
    (a &&& 2 != 0 && b &&& 64 != 0) || (a &&& 8 != 0 && b &&& 128 != 0)⟩

def mask (p q : Bool) : ℕ := 63 + (if p then 64 else 0) + (if q then 128 else 0)

/-- The daughter in bit 0 carries both marked colors. Bits 1 and 2 are
their respective mothers. Bit 5 is an unmarked mother. -/
def central : Pattern :=
  ⟨3,5,8,16, fun a b => a &&& 1 != 0 && b &&& 32 != 0⟩

def centralMask (extra : Bool) : ℕ := if extra then 63 else 31

/-- A bijective interpretation of the masks as finite sets of lineage indices. -/
abbrev lineages : ℕ ≃ Finset ℕ := Finset.equivBitIndices

namespace Birth

/-- The mother of focal species i enters in slot i. Slot 4 contains all
copies of the daughter, including a mark exactly for the species in S. -/
def carriers (S i : ℕ) := 2^i ||| if S.testBit i then 16 else 0

def conflict (S a b : ℕ) := a.testBit 4 && b &&& S != 0

def maternal (S : ℕ) : Pattern := ⟨1,2,4,8,conflict S⟩

end Birth

/-- One daughter lineage enters above the duplicated subtree S, together
with one mother lineage per species. Other mothers may be unmarked. -/
def birth (S : ℕ) : Pattern :=
  ⟨Birth.carriers S 0, Birth.carriers S 1, Birth.carriers S 2, Birth.carriers S 3,
    Birth.conflict S⟩

namespace Birth

/-- The external sibling clades meeting the daughter path at speciation
forks contribute one mark per represented species. -/
def external (S : ℕ) : Tree → ℕ
  | .leaf _ => 0
  | .join l r =>
    if 4 ∈ lineages l.mask then
      external S l + if spec (birth S) l.mask r.mask then colors (birth S) r.mask else 0
    else if 4 ∈ lineages r.mask then
      external S r + if spec (birth S) l.mask r.mask then colors (birth S) l.mask else 0
    else 0

/-- A daughter anchor is eligible when at least three marks are in the
daughter and the speciation siblings provide every missing mark. -/
def eligible (S : ℕ) (t : Tree) : Bool :=
  decide (3 ≤ colors (birth S) 16 ∧ colors (birth S) 16 + external S t = 4)

end Birth

end LocusQuartets.Root

namespace LocusQuartets

/-- Count mass for the proposal process, with initial rate times horizon `z`. -/
def proposals (z : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-z) * (1 - Real.exp (-z)) ^ k

/-- Rates per locus and per coalescing pair, in a common time unit.
The first window has length u t². The rapid radiation occupies a further
2 t³, and the long branches have a common interval of length t. -/
structure Rates where
  n : ℕ
  birth : ℝ
  loss : ℝ
  coal : ℝ
  u : ℝ
  taxa : 6 ≤ n
  birth_pos : 0 < birth
  loss_nonneg : 0 ≤ loss
  coal_pos : 0 < coal
  u_nonneg : 0 ≤ u
  width_case : u = 0 ∨ n = 6

namespace Rates

/-- Initial proposal rate. After j proposals there are n(j+1) slots. -/
def rate (p : Rates) : ℝ := p.n * (p.birth + p.loss)

/-- Uniformization rate for ordinary pairs through two proposals. -/
def clock (p : Rates) : ℝ := (3 * (p.n : ℝ))^2 * p.coal

def first (p : Rates) (t : ℝ) := p.u * t^2

def upper (p : Rates) (t : ℝ) := p.first t + 2 * t^3

def height (p : Rates) (t : ℝ) := p.upper t + t + t^3

def load (p : Rates) (t : ℝ) := p.rate * p.height t

/-- Probability at the initial proposal of a birth on a specified active slot. -/
def hit (p : Rates) := p.birth / p.rate

/-- Unnormalized proposal time weight for an interval of length d starting at x. -/
def window (p : Rates) (x d : ℝ) := Real.exp (p.rate*(x+d)) - Real.exp (p.rate*x)

def early (p : Rates) (t : ℝ) := p.window 0 (p.first t)

def middle (p : Rates) (t : ℝ) := p.window (p.upper t) t

def fringe (p : Rates) (t : ℝ) :=
  p.window (p.first t) (2*t^3) + p.window (p.upper t + t) (t^3)

/-- Joint mass with exactly one proposal and that proposal in the specified window. -/
def single (p : Rates) (t weight : ℝ) := Real.exp (-2 * p.load t) * weight

/-- Joint mass with exactly two proposals, both in the middle interval. -/
def both (p : Rates) (t : ℝ) := Real.exp (-3 * p.load t) * p.middle t ^ 2

/-- Joint mass with exactly two proposals and at least one outside the middle. -/
def elsewhere (p : Rates) (t : ℝ) := proposals (p.load t) 2 - p.both t

end Rates


open Root

/-- With k locus proposals, a focal species can supply at most k+1 copies.
The three entries are counts for xy, xz and xw, respectively. -/
structure Report (k : ℕ) where
  xy : Fin ((k+1)^4+1)
  xz : Fin ((k+1)^4+1)
  xw : Fin ((k+1)^4+1)
  deriving DecidableEq, Fintype

def Report.diff {k : ℕ} (r : Report k) : ℝ :=
  (r.xy.val : ℝ) - r.xz.val

/-- The score distribution of a continuation of the experiment. -/
structure Menu (k : ℕ) where
  mass : Report k → ℝ
  nonneg : ∀ r, 0 ≤ mass r
  total : ∑ r, mass r = 1

def Menu.run {k : ℕ} (d : Menu k) (f : ℝ → ℝ) : ℝ :=
  ∑ r, d.mass r * f r.diff

/-- Cycling the three ordinary focal lineages permutes the quartet splits.
The uncycled law may include a missing species or several copies. -/
def Menu.cycle {k : ℕ} (d : Menu k) (f : ℝ → ℝ) : ℝ :=
  ∑ r, d.mass r * (f ((r.xy.val:ℝ)-r.xz.val) + f ((r.xz.val:ℝ)-r.xw.val) +
    f ((r.xw.val:ℝ)-r.xy.val)) / 3

def fair (f : ℝ → ℝ) := (f 1 + f (-1) + f 0) / 3

/-- Test the score difference on each genealogy before taking the weighted mean. -/
def rootTest (p : Pattern) (m : ℕ) (agg : Bool) (a b : Split) (f : ℝ → ℝ) : ℝ :=
  ((histories (size m - 1) m).map (fun h =>
    (h.1:ℝ) * f ((score p agg a h.2 0 1 : ℝ) - score p agg b h.2 0 1))).sum / count m

/-- A mark is flagged if its long branch leads to a pair of sisters. -/
structure Profile where
  x : Bool
  y : Bool
  z : Bool
  w : Bool
  deriving DecidableEq

/-- Contrasts use xy|zw minus xz|yw. -/
def sign : Split → ℝ
  | .xy => 1
  | .xz => -1
  | .xw => 0

def Profile.preference (q : Profile) : ℝ :=
  ((q.x.toNat:ℝ) - q.w.toNat) * ((q.y.toNat:ℝ) - q.z.toNat)

/-- The first two colors of a pattern are the two affected species.
The displayed pairing indicates where they occur in the target contrast. -/
def compareRoots (pattern : Pattern) (m : ℕ) (agg : Bool) (s : Split) (f : ℝ → ℝ) : ℝ :=
  match s with
  | .xy => rootTest pattern m agg .xy .xz f
  | .xz => rootTest pattern m agg .xz .xy f
  | .xw => rootTest pattern m agg .xz .xw f

def shared (agg extra : Bool) (s : Split) :=
  compareRoots central (centralMask extra) agg s

def distinct (agg i j : Bool) (s : Split) :=
  compareRoots doubles (mask i j) agg s

/-- A duplication on a branch with two focal descendants. -/
def sisterBias (agg : Bool) : ℝ := if agg then 3/10 else 37/60

/-- A duplication on a branch with two focal descendants and a third species. -/
def upperBias (agg : Bool) : ℝ := if agg then 1/5 else 209/540

/-- Mixed difference due to the presence of unmarked mothers. -/
def bias (agg : Bool) : ℝ := if agg then 31/132300 else 1/1764

def Profile.pairSum (q : Profile) (agg : Bool) (f : ℝ → ℝ) : ℝ :=
  distinct agg q.x q.y .xy f + distinct agg q.z q.w .xy f +
  distinct agg q.x q.z .xz f + distinct agg q.y q.w .xz f +
  distinct agg q.x q.w .xw f + distinct agg q.y q.z .xw f

/-- A transversal uses one species from each of four blocks.
For a quartet with sisters, xy|zw displays every complete sister pair.
The Boolean records whether both pairs are complete. -/
inductive View
  | transversal (q : Profile) (central : Split)
  | sisters (two : Bool)
  deriving DecidableEq

def pairsIn : Bool → ℝ
  | false => 1
  | true => 2

/-- Conditional laws of the unexposed parts of the experiment.
The indices are counts of locus proposals, including inactive slots. -/
structure Continuation where
  zeroClock : Menu 0
  earlyClock : Menu 1
  earlyOrdinary : Menu 1
  longClock : Menu 1
  longOrdinary : Menu 1
  fringe : Menu 1
  doubleClock : Menu 2
  doubleOrdinary : Menu 2
  outside : Menu 2
  later : (k : ℕ) → Menu k

/-- A clock with no point in an interval of duration d selects the first branch. -/
def guardClock (c d regular exception : ℝ) : ℝ :=
  Real.exp (-c * d) * regular + (1 - Real.exp (-c * d)) * exception

namespace Rates

variable (p : Rates) (t : ℝ) (agg : Bool) (d : Continuation) (f : ℝ → ℝ)

/-- No locus proposals. A pair merger inside a resolving branch fixes the split. -/
def zeroRow (view : View) (d : Continuation) (f : ℝ → ℝ) : ℝ :=
  proposals (p.load t) 0 *
  match view with
  | .transversal _ s =>
    guardClock p.clock (2*t^3)
      (guardClock (2*p.coal) (p.first t) (fair f) (f (sign s)))
      (d.zeroClock.run f)
  | .sisters two =>
    guardClock p.clock (p.upper t)
      (guardClock (pairsIn two*p.coal) t (fair f) (f 1))
      (d.zeroClock.run f)

/-- One proposal during the initial two-branch interval. A birth can hit
either branch, each of which leads to three species on the six-tip tree. -/
def earlyRow (agg : Bool) (view : View) (d : Continuation) (f : ℝ → ℝ) : ℝ :=
  p.single t (p.early t) *
  match view with
  | .transversal _ s =>
    guardClock p.clock (p.height t)
      (2*p.hit * shared agg true s f + (1-2*p.hit) * d.earlyOrdinary.cycle f)
      (d.earlyClock.run f)
  | .sisters _ => d.earlyClock.run f

/-- One proposal on the long branches. The ordinary root inputs of a
transversal contain three exchangeable marks unless an upper merger occurs. -/
def middleRow (agg : Bool) (view : View) (d : Continuation) (f : ℝ → ℝ) : ℝ :=
  p.single t (p.middle t) *
  match view with
  | .transversal _ _ =>
    guardClock p.clock (p.upper t) (d.longOrdinary.cycle f) (d.longClock.run f)
  | .sisters two =>
    guardClock p.clock (p.height t)
      (pairsIn two * p.hit * shared agg false .xy f +
        (1-pairsIn two*p.hit) * d.longOrdinary.cycle f)
      (d.longClock.run f)

/-- Distinct designated long branches can be hit in either order.
Their probabilities use n and 2n slots respectively. -/
def bothOrders : ℝ := p.hit * (p.hit/2) + p.hit * (p.hit/2)

def doubleRow (agg : Bool) (view : View) (d : Continuation) (f : ℝ → ℝ) : ℝ :=
  match view with
  | .transversal q _ =>
    p.both t * guardClock p.clock (p.height t)
      (p.bothOrders * q.pairSum agg f + (1-6*p.bothOrders) * d.doubleOrdinary.cycle f)
      (d.doubleClock.run f) + p.elsewhere t * d.outside.run f
  | .sisters _ => proposals (p.load t) 2 * d.outside.run f

/-- Unconditional test integral on each stratum indexed by proposal count. -/
def stratum (agg : Bool) (view : View) (d : Continuation) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => p.zeroRow t view d f
  | 1 => p.earlyRow t agg view d f + p.middleRow t agg view d f +
      p.single t (p.fringe t) * d.fringe.run f
  | 2 => p.doubleRow t agg view d f
  | k+3 => proposals (p.load t) (k+3) * (d.later (k+3)).run f

def contrast (agg : Bool) (view : View) (d : Continuation) : ℝ :=
  ∑' k, p.stratum t agg view d id k

end Rates

end LocusQuartets

namespace LocusQuartets

open Root MeasureTheory ProbabilityTheory Filter Topology

/-- Leading coefficient at the indicated power on the positive time axis. -/
def Leading (j : ℕ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun t => f t / t^j) (𝓝[>] 0) (𝓝 c)

/-- Independence is only required across families. No independence between
quartets within a family is needed. -/
def Replicates {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (mass : Set ℝ → ℝ) : Prop :=
  (∀ i, Measurable (X i)) ∧ (∀ i A, MeasurableSet A → μ.real (X i ⁻¹' A) = mass A) ∧
    Pairwise (fun i j => IndepFun (X i) (X j) μ)

namespace Rates

variable (p : Rates) (agg : Bool) (v : View) (d : Continuation)

def events (t : ℝ) (A : Set ℝ) : ℝ :=
  ∑' k, p.stratum t agg v d (A.indicator 1) k

/-- Coefficient of the contrast xy|zw against xz|yw. -/
def crossTerm (agg : Bool) (q : Profile) (s : Split) :=
  p.birth^2 * bias agg * q.preference +
    2*p.u * (p.coal + p.birth * upperBias agg) * sign s

def sistersTerm (agg two : Bool) :=
  pairsIn two * (p.coal + p.birth * sisterBias agg)

/-- The critical coefficient of the time shared by each central pair of blocks. -/
def threshold (p : Rates) (agg : Bool) :=
  p.birth^2 * bias agg / (2 * (p.coal + p.birth * upperBias agg))

end Rates

end LocusQuartets

namespace LocusQuartets.Geometry

variable {α : Type*}

/-- Two oriented bipartitions are compatible if one of their four intersections is empty. -/
def Compatible (A B : Set α) : Prop :=
  ∀ ⦃a b c d : α⦄, a ∈ A → b ∈ A → c ∉ A → d ∉ A →
    a ∈ B → b ∉ B → c ∈ B → d ∉ B → False

/-- An unrooted binary topology in the split representation. Both orientations of each
edge, including pendant edges, belong to the maximal compatible family. -/
@[ext] structure Topology (α : Type*) where
  side : Set (Set α)
  proper : ∀ ⦃A⦄, A ∈ side → A.Nonempty ∧ Aᶜ.Nonempty
  compatible : ∀ ⦃A B⦄, A ∈ side → B ∈ side → Compatible A B
  maximal : ∀ ⦃A⦄, A.Nonempty → Aᶜ.Nonempty → (∀ B ∈ side, Compatible A B) → A ∈ side

namespace Topology

variable (T : Topology α)

/-- The bipartition with side A occurs along an edge. -/
def Edge (A : Set α) : Prop := A ∈ T.side

/-- A split separating a,b from c,d displays ab|cd when the taxa are distinct. -/
def Displays (a b c d : α) : Prop :=
  ∃ A, T.Edge A ∧ a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A

def Cherry (a b : α) : Prop := a ≠ b ∧ T.Edge {a,b}

end Topology

end LocusQuartets.Geometry

namespace LocusQuartets

open LocusQuartets.Geometry Root
open scoped Classical

/-- An ordered list of four different species. -/
structure Frame (α : Type*) where
  x : α
  y : α
  z : α
  w : α
  xy : x ≠ y
  zw : z ≠ w
  xz : x ≠ z
  xw : x ≠ w
  yz : y ≠ z
  yw : y ≠ w

namespace Frame

variable {α : Type*}

instance [Finite α] : Finite (Frame α) :=
  Finite.of_injective (fun f : Frame α => (f.x,f.y,f.z,f.w)) (by
    rintro ⟨x,y,z,w,hxy,hzw,hxz,hxw,hyz,hyw⟩ ⟨a,b,c,d,_,_,_,_,_,_⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    rfl)

instance [Finite α] : Fintype (Frame α) := Fintype.ofFinite _

def cross : Equiv.Perm (Frame α) :=
  Equiv.mk (fun f => ⟨f.x,f.z,f.y,f.w,f.xz,f.yw,f.xy,f.xw,f.yz.symm,f.zw⟩)
    (fun f => ⟨f.x,f.z,f.y,f.w,f.xz,f.yw,f.xy,f.xw,f.yz.symm,f.zw⟩)
    (fun _ => rfl) (fun _ => rfl)

def flip : Equiv.Perm (Frame α) :=
  Equiv.mk (fun f => ⟨f.x,f.y,f.w,f.z,f.xy,f.zw.symm,f.xw,f.xz,f.yw,f.yz⟩)
    (fun f => ⟨f.x,f.y,f.w,f.z,f.xy,f.zw.symm,f.xw,f.xz,f.yw,f.yz⟩)
    (fun _ => rfl) (fun _ => rfl)

def Shows (f : Frame α) (T : Topology α) := T.Displays f.x f.y f.z f.w

def split (f : Frame α) (T : Topology α) : Split :=
  if f.Shows T then .xy else if (cross f).Shows T then .xz else .xw

end Frame


/-- Weights indexed by the two pairs of a species quartet. -/
abbrev Weights (α : Type*) := Set α → Set α → ℝ

variable {α : Type*}

def Frame.weight (f : Frame α) (W : Weights α) := W {f.x,f.y} {f.z,f.w}

variable [Finite α]

/-- Sum over ordered frames. Each displayed species split occurs eight times. -/
def objective (W : Weights α) (T : Topology α) :=
  ∑ f : Frame α, if f.Shows T then f.weight W else 0

end LocusQuartets

namespace LocusQuartets

open LocusQuartets.Frame LocusQuartets.Geometry
open scoped Classical
variable {α ι : Type*}

/-- An embedding gives disjoint two-species blocks. The remaining labels
are singleton blocks. -/
abbrev Pairs (ι α : Type*) := ι × Bool ↪ α

namespace Pairs

variable (e : Pairs ι α)

def Together (a b : α) : Prop :=
  ∃ i, (a = e (i,false) ∧ b = e (i,true)) ∨ (a = e (i,true) ∧ b = e (i,false))

def Keeps (T : Topology α) : Prop :=
  ∀ i, T.Cherry (e (i,false)) (e (i,true))

def Groups (T : Topology α) : Prop := e.Keeps T ∧ T.Edge (Set.range e)

def Whole (f : Frame α) : Prop := e.Together f.x f.y ∨ e.Together f.z f.w

/-- When the frame contains both members of a block, they are in the
first candidate split. -/
def Faces (f : Frame α) : Prop :=
  ¬ e.Whole (cross f) ∧ ¬ e.Whole (cross (flip f))

def profile (f : Frame α) : Profile :=
  ⟨decide (f.x ∈ Set.range e), decide (f.y ∈ Set.range e),
   decide (f.z ∈ Set.range e), decide (f.w ∈ Set.range e)⟩

def two (f : Frame α) : Bool :=
  decide (e.Together f.x f.y ∧ e.Together f.z f.w)

def view (B : Topology α) (f : Frame α) : View :=
  if e.Whole f then .sisters (e.two f) else .transversal (e.profile f) (f.split B)

end Pairs

end LocusQuartets

namespace LocusQuartets

open LocusQuartets.Frame Filter Topology MeasureTheory
variable {α ι Ω : Type*} [Finite α]

/-- Normalized total weights in the first m families. -/
def average (W : ℕ → Ω → Weights α) (ω : Ω) (m : ℕ) : Weights α :=
  fun A B => (∑ i ∈ Finset.range m, W i ω A B) / (m:ℝ)

open scoped Classical

/-- Each frame compares one pair of incompatible species splits. -/
def disagreements (T U : Geometry.Topology α) : Finset (Frame α) :=
  Finset.univ.filter fun f => f.Shows T ∧ (cross f).Shows U

def scores (W : ℕ → Ω → Weights α) (ω : Ω) (m : ℕ) :=
  objective (average W ω m)

def difference (W : ℕ → Ω → Weights α) (f : Frame α) (i : ℕ) (ω : Ω) :=
  f.weight (W i ω) - (cross f).weight (W i ω)

def Optimal (L : Geometry.Topology α → ℝ) (T : Geometry.Topology α) :=
  ∀ U, L U ≤ L T

def Wins (G : Geometry.Topology α → Prop) (L : Geometry.Topology α → ℝ) :=
  ∀ U, Optimal L U → G U

variable [MeasurableSpace Ω]

/-- Expected score of one family, in the ordered frame convention of
`objective`. -/
def population (μ : Measure Ω) (Y : Ω → Weights α) (T : Geometry.Topology α) :=
  ∫ ω, objective (Y ω) T ∂μ

/-- Every optimal topology has the specified property almost surely from
some sample size on, and the success probability tends to one. -/
def Selects (μ : Measure Ω) (W : ℕ → Ω → Weights α) (G : Geometry.Topology α → Prop) :=
  (∀ᵐ ω ∂μ, ∀ᶠ m in atTop, Wins G (scores W ω m)) ∧
  Tendsto (fun m => μ.real {ω | Wins G (scores W ω m)}) atTop (𝓝 1)

namespace Rates

variable (p : Rates) (agg : Bool) (e : Pairs ι α) (B : Geometry.Topology α)

/-- Marginal score laws by quartet. The observations of different quartets
within a single family may have an arbitrary joint distribution. -/
def Observations (t : ℝ) (μ : Measure Ω) (W : ℕ → Ω → Weights α) :=
  (∀ i A C, Measurable (fun ω => W i ω A C)) ∧
  ∀ f : Frame α, e.Faces f → ∃ d, Replicates μ (difference W f)
    (p.events agg (e.view B f) d t)

end Rates

end LocusQuartets

namespace LocusQuartets

open MeasureTheory

/-- Score reports conditioned on the number of locus proposals. -/
abbrev Family := (k : ℕ) → Menu k

namespace Family

def events (b : Family) (z : ℝ) (A : Set ℝ) :=
  ∑' k, proposals z k * (b k).run (A.indicator 1)

def mean (b : Family) (z : ℝ) :=
  ∑' k, proposals z k * (b k).run id

end Family

open Root MeasureTheory

section
variable {Ω α : Type*} [MeasurableSpace Ω]

/-- The marginal law of the number of proposals in one family. -/
def ProposalCounts (μ : Measure Ω) (K : Ω → ℕ) (z : ℝ) : Prop :=
  Measurable K ∧ ∀ k, μ.real {ω | K ω = k} = proposals z k

/-- At most k+1 copies per species give at most (k+1)⁴ choices of a
quartet. The proposal count and the weights can be dependent. -/
def CopyBound (μ : Measure Ω) (Y : Ω → Weights α) (z : ℝ) : Prop :=
  ∃ K, ProposalCounts μ K z ∧
    ∀ f : Frame α, ∀ᵐ ω ∂μ, |f.weight (Y ω)| ≤ ((K ω:ℝ)+1)^4
end

/-- A quiet proposal leaves either three unrestricted marks, or a
single completed daughter in slot 4. In the latter case q is the
conditional probability of a resolving pair merger before the first
meeting of three marks within that daughter. -/
inductive Input
  | symmetric (a : Menu 1)
  | common (m S : ℕ) (slots : lineages 31 ⊆ lineages m)
      (x : 0 ∈ lineages S) (y : 1 ∈ lineages S) (u : Split) (alt : u ≠ .xy)
      (q : Set.Icc (0:ℝ) 1)

def Input.atRoot (S : ℕ) (u : Split) (q : ℝ) (agg : Bool) (f : ℝ → ℝ) (t : Tree) :=
  let y := (score (birth S) agg .xy t 0 1 : ℝ) - score (birth S) agg u t 0 1
  if Birth.eligible S t then q * f (y+1) + (1-q) * fair (fun x => f (y+x)) else f y

def Input.run (agg : Bool) (f : ℝ → ℝ) : Input → ℝ
  | .symmetric a => a.cycle f
  | .common m S _ _ _ u _ q =>
    ((histories (size m - 1) m).map (fun h =>
      (h.1:ℝ) * Input.atRoot S u q agg f h.2)).sum / count m

/-- With a single proposal the ordinary clock is independent of the
proposal and the bounded daughter process. The mixing variable includes
the birth location and unmarked arrivals. -/
def OneProposal (agg : Bool) (m : ℝ) (b : Menu 1) : Prop :=
  ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (q : ℝ → Input) (d : Menu 1),
    ∀ f, Integrable (fun x => (q x).run agg f) ν ∧
      b.run f = guardClock 1 m (∫ x, (q x).run agg f ∂ν) (d.run f)

/-- In coalescent units, x is a lower bound on the internal length.
The clock load m covers all ordinary pair events with one proposal. -/
def Reduced (agg : Bool) (m x : ℝ) (b : Family) :=
  (∃ L, x ≤ L ∧ ∀ f, (b 0).run f = guardClock 1 L (fair f) (f 1)) ∧ OneProposal agg m (b 1)

/-- A central interval added above the two subtrees. The before and after
lengths are a and a+d. -/
structure Extension where
  t : ℝ
  a : ℝ
  d : ℝ
  time : 0 < t
  start : 0 ≤ a
  longer : 0 < d
  short : a + d ≤ t

abbrev Curve := ℝ → ℝ → (k : ℕ) → Menu k

namespace Rates

variable (p : Rates)

/-- Each side has a long segment and a terminal fringe of length t³. -/
def span (t s : ℝ) := s + t + t^3

def mass (t s : ℝ) (k : ℕ) := proposals (p.rate * span t s) k

def response (g : Curve) (t s : ℝ) : ℝ :=
  ∑' k, p.mass t s k * (g t s k).run id

def carried (u : Extension) (k : ℕ) :=
  Real.exp (-p.rate*u.d) * p.mass u.t u.a k

def fresh (u : Extension) (k : ℕ) :=
  p.mass u.t (u.a + u.d) k - p.carried u k

def pairClock (k : ℕ) := ((k+1 : ℝ)*p.n)^2 * p.coal

def additional (u : Extension) (agg : Bool) (silent clock : Menu 1)
    (f : ℝ → ℝ) :=
  guardClock p.clock (span u.t (u.a+u.d))
    (2*p.hit * shared agg true .xy f + (1-2*p.hit) * silent.cycle f) (clock.run f)

/-- A fresh interval with no locus proposal leaves the genealogy unchanged
until an ordinary pair clock rings. A sole proposal in the fresh interval
can hit either side. All other fresh-proposal outcomes may vary freely. -/
def Extends (agg : Bool) (g : Curve) : Prop :=
  (∀ t s, 0 < t → 0 ≤ s → s ≤ t → ∀ f, (g t s 0).run f =
    guardClock (2*p.coal) s (fair f) (f 1)) ∧
  ∀ (u : Extension) (k : ℕ), 1 ≤ k →
    ∃ (merge new : Menu k) (silent clock : Menu 1), ∀ f,
      p.mass u.t (u.a + u.d) k * (g u.t (u.a + u.d) k).run f =
        p.carried u k * guardClock (p.pairClock k) u.d
          ((g u.t u.a k).run f) (merge.run f) +
        p.fresh u k * (if k = 1 then p.additional u agg silent clock f else new.run f)

/-- The response for the true split against the cherry grouping.
The reference length leaves a rapid initial radiation at each t. -/
def Calibrated (p : Rates) (agg : Bool) (g : Curve) :=
  p.Extends agg g ∧ ∀ t, 0 < t → ∃ d, ∀ k f,
    p.mass t (2*t^3) k * (g t (2*t^3) k).run f =
      p.stratum t agg (.transversal ⟨true,false,true,false⟩ .xy) d f k

end Rates

/-- Exact sign classification on the interval of central branch lengths. -/
def Crossing (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < q t ∧ q t < t ∧ F t (q t) = 0 ∧
    (∀ s, 0 ≤ s → s < q t → F t s < 0) ∧
    (∀ s, q t < s → s ≤ t → 0 < F t s)

end LocusQuartets

namespace LocusQuartets.Six

open Filter Topology MeasureTheory

/-- The species in order are a, a', c, c', b, d. -/
abbrev Taxon := Fin 6

def pairs : Pairs Bool Taxon :=
  ⟨fun p => if p.1 then (if p.2 then 3 else 2) else (if p.2 then 1 else 0), by
    rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ h <;> simp at h ⊢⟩

abbrev Tree := Geometry.Topology Taxon

def TrueTree (B : Tree) : Prop := pairs.Keeps B ∧ B.Edge {0,1,4}
def FalseTree (T : Tree) : Prop := pairs.Groups T

/-- Every sufficiently small fixed time yields the asserted optimizer in
the independent-family limit. -/
def Predicts (p : Rates) (agg : Bool) (B T : Tree) :=
  ∀ᶠ t in 𝓝[>] 0, ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights Taxon),
      p.Observations agg pairs B t μ W → Selects μ W (fun U => U = T)

/-- A population prediction compares the expectations of the scores
themselves. The sample conclusions use the same range of positive times. -/
def PopulationPredicts (p : Rates) (agg : Bool) (B T : Tree) :=
  ∀ᶠ t in 𝓝[>] 0, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights Taxon),
    p.Observations agg pairs B t μ W → CopyBound μ (W 0) (p.load t) →
    (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
    (∀ U, Optimal (population μ (W 0)) U ↔ U = T) ∧ Selects μ W (fun U => U = T)

open ProbabilityTheory Rates LocusQuartets.Frame
open scoped Classical

variable {Ω : Type*}

def vote (W : ℕ → Ω → Weights Taxon) (B T : Tree) (i : ℕ) (ω : Ω) :=
  ∑ f ∈ disagreements B T, difference W f i ω

variable [MeasurableSpace Ω]

/-- At a tie use joint i.i.d. family comparisons. A gene tree displaying
all true quartets witnesses the last event. -/
def Joint (μ : Measure Ω) (W : ℕ → Ω → Weights Taxon) (B T : Tree) :=
  iIndepFun (vote W B T) μ ∧
    (∀ i, IdentDistrib (vote W B T i) (vote W B T 0) μ μ) ∧
    0 < μ {ω | ∀ f ∈ disagreements B T, difference W f 0 ω = 1}

def Marginals (μ : Measure Ω) (W : ℕ → Ω → Weights Taxon)
    (B : Tree) (b : Frame Taxon → Family) (z : ℝ) :=
  (∀ i A C, Measurable (fun ω => W i ω A C)) ∧
  ∀ f : Frame Taxon, f.Shows B → Replicates μ (difference W f) ((b f).events z)

/-- Limiting probability of being the unique maximizer. -/
def Half (μ : Measure Ω) (W : ℕ → Ω → Weights Taxon) (B : Tree) :=
  Tendsto (fun n => μ.real {ω | Wins (fun U => U = B) (scores W ω n)}) atTop (𝓝 (1/2))

/-- At a central length of zero, exchanging b and d interchanges the
two mixed topologies. -/
def Other (p : Rates) (agg : Bool) (j : Curve) :=
  p.Extends agg j ∧ ∀ t, 0 < t → ∀ k f,
    (j t 0 k).run f = (j t 0 k).run (fun x => f (-x))

/-- Project the score observations to true-versus-alternative frames.
The resolving branches for a quartet containing sisters have length at
least t. All other frames use the two transversal contrasts. -/
def Experiment (p : Rates) (agg : Bool) (g j : Curve) (B T : Tree)
    (t s : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℕ → Ω → Weights Taxon) :=
  ∃ b, Marginals μ W B b (p.rate * span t s) ∧
    ∀ f, f.Shows B → if pairs.Whole f then Reduced agg (p.clock * span t s) (p.coal*t) (b f)
      else b f = if (cross f).Shows T then g t s else j t s

/-- The exact outcome at every positive central length in the given range. -/
def Phase (p : Rates) (agg : Bool) (g j : Curve) (B T : Tree) (q : ℝ → ℝ) (t : ℝ) :=
  ∀ s, 0 < s → s ≤ t → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights Taxon), Experiment p agg g j B T t s μ W →
      (s < q t → Selects μ W (fun U => U = T)) ∧
      (q t < s → Selects μ W (fun U => U = B)) ∧
      (s = q t → Joint μ W B T → Selects μ W (fun U => U = B ∨ U = T) ∧ Half μ W B ∧ Half μ W T)

/-- All optimizers of the expected objective at every allowed central
length. At equality the empirical optimizers eventually lie among them. -/
def PopulationPhase (p : Rates) (agg : Bool) (g j : Curve) (B T : Tree)
    (q : ℝ → ℝ) (t : ℝ) :=
  ∀ s, 0 < s → s ≤ t → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights Taxon), Experiment p agg g j B T t s μ W →
      CopyBound μ (W 0) (p.rate * span t s) →
      (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
      (s < q t → ∀ U, Optimal (population μ (W 0)) U ↔ U = T) ∧
      (q t < s → ∀ U, Optimal (population μ (W 0)) U ↔ U = B) ∧
      (s = q t → (∀ U, Optimal (population μ (W 0)) U ↔ U = B ∨ U = T) ∧
        Selects μ W (fun U => U = B ∨ U = T))

end LocusQuartets.Six

-- END SHARED DEFINITIONS

namespace LocusQuartetsChallenge

open LocusQuartets LocusQuartets.Six Filter Topology MeasureTheory
open scoped Classical

theorem root_calculation :
    Root.count 255 = 1587600 ∧
    Root.votes Root.doubles true .xy 255 = 145794 ∧
    Root.votes Root.doubles true .xz 255 = 126662 ∧
    Root.votes Root.doubles false .xy 255 = 262848 ∧
    Root.votes Root.doubles false .xz 255 = 195420 := by
  sorry

theorem normalization (p : Rates) (agg : Bool) (v : View) (d : Continuation)
    (t : ℝ) (ht : 0 < t) : p.events agg v d t Set.univ = 1 := by
  sorry

theorem transversal (p : Rates) (agg : Bool) (d : ℝ → Continuation)
    (q : Profile) (s : Root.Split) :
    Leading 2 (fun t => p.contrast t agg (.transversal q s) (d t)) (p.crossTerm agg q s) := by
  sorry

theorem sisters (p : Rates) (agg two : Bool) (d : ℝ → Continuation) :
    Leading 1 (fun t => p.contrast t agg (.sisters two) (d t)) (p.sistersTerm agg two) := by
  sorry

theorem wrong_optimum (p : Rates) (h : p.u = 0) :
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧ ∀ r, PopulationPredicts p r B T := by
  sorry

theorem simultaneous (p : Rates) (agg : Bool) (h : p.u = 0) :
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
      ∀ᶠ t in 𝓝[>] 0, ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (W : ℕ → Ω → Weights Taxon),
        p.Observations agg pairs B t μ W ∧ (∀ i ω A C, W i ω A C = W i ω C A) ∧
        (∀ i, CopyBound μ (W i) (p.load t)) ∧
        (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
        (∀ U, Optimal (population μ (W 0)) U ↔ U = T) ∧ Selects μ W (fun U => U = T) := by
  sorry

theorem single_birth (m S : ℕ) (hm : Root.lineages 31 ⊆ Root.lineages m)
    (hx : 0 ∈ Root.lineages S) (hy : 1 ∈ Root.lineages S) (agg : Bool) (s : Root.Split) :
    0 ≤ rootTest (Root.birth S) m agg .xy s id := by
  sorry

theorem one_proposal (a : Input) (agg : Bool) : 0 ≤ a.run agg id := by
  sorry

theorem quadratic_bound (agg : Bool) (b : Family) (z m x : ℝ) (h : Reduced agg m x b)
    (hz : 0 ≤ z) (hs : z ≤ 1/32) (hm : 0 ≤ m) (hx : 0 < x) (hu : x ≤ 1) :
    x/4 - (16*z*m + 97*z^2) < b.mean z := by
  sorry

theorem recovery {α Ω : Type*} [Finite α] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → Ω → Weights α)
    (B : LocusQuartets.Geometry.Topology α) (agg : Bool) (z m x : ℝ)
    (hz : 0 ≤ z) (hs : z ≤ 1/32) (hm : 0 ≤ m) (hx : 0 < x) (hu : x ≤ 1)
    (hl : 4*(16*z*m + 97*z^2) ≤ x) (hw : ∀ i A C, Measurable (fun ω => W i ω A C))
    (hc : CopyBound μ (W 0) z)
    (ho : ∀ f : Frame α, f.Shows B → ∃ b, Reduced agg m x b ∧
      Replicates μ (difference W f) (b.events z)) :
    (∀ U, Integrable (fun ω => objective (W 0 ω) U) μ) ∧
    (∀ f : Frame α, f.Shows B → 0 < ∫ ω, difference W f 0 ω ∂μ) ∧
    (∀ U, Optimal (population μ (W 0)) U ↔ U = B) ∧ Selects μ W (fun U => U = B) := by
  sorry

theorem transition (p : Rates) (agg : Bool) (B T : Tree) (g j : Curve)
    (hp : p.u = 0) (hb : TrueTree B) (ht : FalseTree T)
    (hg : p.Calibrated agg g) (hj : Other p agg j) :
    ∃ q, Leading 2 q (p.threshold agg) ∧ ∀ᶠ t in 𝓝[>] 0,
      Crossing (p.response g) q t ∧ PopulationPhase p agg g j B T q t ∧
      Phase p agg g j B T q t := by
  sorry

theorem thresholds (p : Rates) : 0 < p.threshold true ∧ p.threshold true < p.threshold false := by
  sorry

theorem ordered (p : Rates) (g f : Curve)
    (hl : p.Calibrated true g) (hr : p.Calibrated false f) (hp : p.u = 0) :
    ∃ q r : ℝ → ℝ, Leading 2 q (p.threshold true) ∧ Leading 2 r (p.threshold false) ∧
      ∀ᶠ t in 𝓝[>] 0, q t < r t ∧ Crossing (p.response g) q t ∧ Crossing (p.response f) r t := by
  sorry

end LocusQuartetsChallenge
