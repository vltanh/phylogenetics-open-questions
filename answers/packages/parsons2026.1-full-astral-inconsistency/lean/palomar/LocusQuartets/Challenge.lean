module

public import Mathlib

/-!
# Quartet selection in a rapid radiation

The input is the projected family experiment. A uniformized birth and loss
process supplies the proposal count and the times of its points. Each
revealed branch uses a Kingman genealogy or a forced split. Menus give
the laws of the unexposed branches. Profiles record which focal species
have an unselected sister. The flag `agg` selects one vote per anchor for
true and one per accepted copy choice for false.

The root calculation checks the lineage masks with both sister mothers.
Normalization and the score limits apply to arbitrary continuation laws.
The six species are a, a', c, c', b, d in that order. A false central
edge groups the cherries. The threshold statements distinguish the two
scoring rules. For general block sets, grouping concerns all maximizers.
Observations specify the marginal event probabilities of the score
differences. The identification of these marginals in the full continuous
genealogy process is a separate step in the paper.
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

def scores (W : ℕ → Ω → Weights α) (ω : Ω) (m : ℕ) :=
  objective (average W ω m)

def difference (W : ℕ → Ω → Weights α) (f : Frame α) (i : ℕ) (ω : Ω) :=
  f.weight (W i ω) - (cross f).weight (W i ω)

def Optimal (L : Geometry.Topology α → ℝ) (T : Geometry.Topology α) :=
  ∀ U, L U ≤ L T

def Wins (G : Geometry.Topology α → Prop) (L : Geometry.Topology α → ℝ) :=
  ∀ U, Optimal L U → G U

variable [MeasurableSpace Ω]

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
    ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧ ∀ r, Predicts p r B T := by
  sorry

theorem below_threshold (p : Rates) (agg : Bool) (B T : Tree) (ht : FalseTree T)
    (h : p.u < p.threshold agg) : Predicts p agg B T := by
  sorry

theorem above_threshold (p : Rates) (agg : Bool) (B : Tree) (hb : TrueTree B)
    (h : p.threshold agg < p.u) : Predicts p agg B B := by
  sorry

theorem thresholds (p : Rates) : 0 < p.threshold true ∧ p.threshold true < p.threshold false := by
  sorry

theorem separation (b m c : ℝ) (hb : 0 < b) (hm : 0 ≤ m) (hc : 0 < c) :
    ∃ u : ℝ, ∃ hu : 0 ≤ u,
      let r : Rates := ⟨6,b,m,c,u,le_rfl,hb,hm,hc,hu,.inr rfl⟩
      r.threshold true < u ∧ u < r.threshold false ∧
        ∃ B T : Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
          Predicts r true B B ∧ Predicts r false B T := by
  sorry

theorem forced_grouping {α ι Ω : Type*} [Finite α] [MeasurableSpace Ω]
    (p : Rates) (agg : Bool) (e : Pairs ι α) (B : LocusQuartets.Geometry.Topology α)
    (h : p.u = 0) (ha : (Set.range e).Nonempty) (hb : (Set.range e)ᶜ.Nonempty) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : ℕ → Ω → Weights α), p.Observations agg e B t μ W → Selects μ W e.Groups := by
  sorry

end LocusQuartetsChallenge
