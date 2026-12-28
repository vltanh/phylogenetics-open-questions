module

public import RootBlob.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

/-- Weights on positions of a single ancestral lineage. -/
abbrev Weights (E : Type*) := E → ℝ

/-- Conditional probability that the first two labels form an unrooted pair. -/
abbrev Kernel (E : Type*) := E → E → E → E → ℝ

/-- Pairing against a signed measure. -/
def av (w : Weights E) (f : E → ℝ) : ℝ := ∑ i, w i * f i

/-- Signed quadratic form at a fixed first pair. -/
def slice (K : Kernel E) (a b : E) (w : Weights E) : ℝ :=
  ∑ c, ∑ d, w c * w d * K a b c d

/-- The law of a single lineage after a stochastic transition. -/
def push (w : Weights E) (M : E → Weights E) : Weights E :=
  fun j => ∑ i, w i * M i j

/-- Conditional independent movement of the four labels. -/
def route (M : E → Weights E) (K : Kernel E) : Kernel E :=
  fun a b c d => quartetForm K (M a) (M b) (M c) (M d)

variable [DecidableEq E]

/-- A deterministic transition to a specified population. -/
def point (a : E) : Weights E := fun i => if i = a then 1 else 0

/-- Conditional quartet response when a pair in population `z` must coalesce.
At multiplicity at least three, exchangeability gives a uniform quartet. -/
def resolve (z : E) (K : Kernel E) : Kernel E :=
  fun a b c d =>
    if a = z ∧ b = z then
      if c = z ∨ d = z then 1 / 3 else 1
    else if a = z ∨ b = z then
      if c = z ∧ d = z then 1 / 3 else if c = z ∨ d = z then 0 else K a b c d
    else if c = z ∧ d = z then 1 else K a b c d

/-- Passage through one population. `s` is the survival probability for two lineages. -/
def waitIn (z : E) (s : ℝ) (K : Kernel E) : Kernel E :=
  fun a b c d => s * K a b c d + (1 - s) * resolve z K a b c d

/-- Rate at which the first coalescence resolves the target split. -/
def matchRate (z a b c d : E) : ℝ :=
  (if a = z ∧ b = z then 1 else 0) + if c = z ∧ d = z then 1 else 0

/-- Total rate of all available pairs in a population. -/
def pairRate (z a b c d : E) : ℝ :=
  matchRate z a b c d + matchRate z a c b d + matchRate z a d b c

/-- Rate-one exponential clocks on unordered pairs. A zero rate gives unit survival. -/
def first (z : E) (t : ℝ) (K : Kernel E) : Kernel E :=
  fun a b c d =>
    let r := pairRate z a b c d
    let s := Real.exp (-(r * t))
    s * K a b c d + (1 - s) * (matchRate z a b c d / r)

/-- Stochastic row update, moving only the lineages in position `z`. -/
def redirect (z : E) (r : Weights E) : E → Weights E :=
  fun a => if a = z then r else point a

/-- Squared single-lineage signal for signed input and an arbitrary matrix.
Only rows along the specified list are read. -/
def signal (t : E → ℝ) (M : E → Weights E) : List E → Weights E → ℝ
  | [], _ => 0
  | z :: l, w => (Real.exp (t z) - 1) * w z ^ 2 +
    signal t M l (push w (redirect z (M z)))

/-- Deterministic routes see the same positive population intervals. -/
def sameVisits (t : E → ℝ) (σ : E → E) : List E → E → E → Prop
  | [], _, _ => True
  | z :: l, a, b => (t z = 0 ∨ (a = z ↔ b = z)) ∧
    sameVisits t σ l (if a = z then σ z else a) (if b = z then σ z else b)

/-- A backwards sequence of population intervals and stochastic transitions. -/
inductive Plan (E : Type*) [Fintype E] where
  | root
  | wait (z : E) (t : ℝ) (ht : 0 ≤ t) (tail : Plan E)
  | move (M : E → Weights E) (hM : ∀ a, IsProbability (M a)) (tail : Plan E)

namespace Plan

/-- First-merger recursion with an exchangeable ancestral population. -/
def run : Plan E → Kernel E
  | root => fun _ _ _ _ => 1 / 3
  | wait z t _ p => waitIn z (Real.exp (-t)) p.run
  | move M _ p => route M p.run

/-- Total length of finite population intervals. -/
def cost : Plan E → ℝ
  | root => 0
  | wait _ t _ p => t + p.cost
  | move _ _ p => p.cost

/-- Sum of squared single-lineage occupancy contrasts, weighted by interval length. -/
def contrast : Plan E → Weights E → Weights E → ℝ
  | root, _, _ => 0
  | wait z t _ p, g, d => (Real.exp t - 1) * (d z - g z) ^ 2 + p.contrast g d
  | move M _ p, g, d => p.contrast (push g M) (push d M)

/-- Equality of single-lineage occupancy at every positive interval. -/
def Balanced : Plan E → Weights E → Weights E → Prop
  | root, _, _ => True
  | wait z t _ p, g, d => (t = 0 ∨ g z = d z) ∧ p.Balanced g d
  | move M _ p, g, d => p.Balanced (push g M) (push d M)

/-- Concatenate population histories in backwards order. -/
def append : Plan E → Plan E → Plan E
  | root, q => q
  | wait z t ht p, q => wait z t ht (p.append q)
  | move M hM p, q => move M hM (p.append q)

/-- Single-lineage distribution at the end of the history. -/
def exitLaw : Plan E → Weights E → Weights E
  | root, g => g
  | wait _ _ _ p, g => p.exitLaw g
  | move M _ p, g => p.exitLaw (push g M)

/-- At each active population at least one side has no mass. -/
def Exclusive : Plan E → Weights E → Weights E → Prop
  | root, _, _ => True
  | wait z _ _ p, g, d => (g z = 0 ∨ d z = 0) ∧ p.Exclusive g d
  | move M _ p, g, d => p.Exclusive (push g M) (push d M)

/-- Independent populations entering the common ancestral population directly. -/
def star (t : E → ℝ) (ht : ∀ i, 0 ≤ t i) : List E → Plan E
  | [] => root
  | z :: l => wait z (t z) (ht z) (star t ht l)

end Plan

/-- Lower bounds for kernel entries and signed slices with the same parameter. -/
structure Good (S : ℝ) (K : Kernel E) : Prop where
  laws : QuartetLaws K
  pos : 0 < S
  le_one : S ≤ 1
  entry : ∀ a b c d, S / 3 ≤ K a b c d
  energy : ∀ a b w, S / 3 * (∑ i, w i) ^ 2 ≤ slice K a b w

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite populations ordered from tips to ancestors. The terminal root exits
to itself. A locus variable determines all parental rows. -/
structure Network (E Ω : Type*) [Fintype E] [DecidableEq E] [MeasurableSpace Ω] where
  order : List E
  distinct : order.Nodup
  cover : ∀ a, a ∈ order
  root : E
  length : E → ℝ
  nonneg : ∀ a, 0 ≤ length a
  row : Ω → E → Weights E
  prob : ∀ ω a, IsProbability (row ω a)
  measurable : ∀ a b, Measurable fun ω => row ω a b
  terminal : ∀ ω, row ω root = point root
  ancestral : ∀ ω a b, a ≠ root → 0 < row ω a b → order.idxOf a < order.idxOf b

namespace Network

/-- Backwards traversal for a list of populations. -/
def walk (N : Network E Ω) (ω : Ω) : List E → Plan E
  | [] => .root
  | a :: l =>
    .wait a (N.length a) (N.nonneg a)
      (.move (redirect a (N.row ω a)) (by
        intro b
        unfold redirect
        split
        · exact N.prob ω a
        · exact ⟨by intro i; unfold point; split <;> norm_num, by simp [point]⟩) (N.walk ω l))

/-- First coalescence in the network. At the infinite root population only
the relative pair rates enter. On each finite edge all available pairs race. -/
def raw (N : Network E Ω) (ω : Ω) : List E → Kernel E
  | [] => fun a b c d => matchRate N.root a b c d / pairRate N.root a b c d
  | z :: l => first z (N.length z) (route (redirect z (N.row ω z)) (N.raw ω l))

/-- The row law stays on the permitted parents and its support contains
all deterministic switchings. This allows both atomic and continuous laws. -/
def Supports (N : Network E Ω) (μ : MeasureTheory.Measure Ω) (A : E → E → Prop) : Prop :=
  (∀ a, ∃ b, A a b) ∧
  (∀ ω a b, N.row ω a b ≠ 0 → A a b) ∧
  ∀ σ : E → E, (∀ a, A a (σ a)) → ∀ U : Set (E → Weights E),
    IsOpen U → (fun a => point (σ a)) ∈ U → μ {ω | N.row ω ∈ U} ≠ 0

/-- The quartet probability at two entrance populations, averaged over loci. -/
def matching (N : Network E Ω) (μ : MeasureTheory.Measure Ω) (u v : E) : ℝ :=
  ∫ ω, N.raw ω N.order u u v v ∂μ

/-- Survival along separate stems, followed by the entrance response. -/
def stemCF (q t : ℝ) : ℝ := 1 - Real.exp (-t) * (1 - q)

/-- Matching response with lengths `a,b` available to the separate pairs
before the entrances. -/
def stemmed (N : Network E Ω) (μ : MeasureTheory.Measure Ω) (u v : E) (a b : ℝ) : ℝ :=
  ∫ ω, first u a (first v b (N.raw ω N.order)) u u v v ∂μ

/-- Length giving a tree edge the specified matching concordance factor. -/
def effective (q : ℝ) : ℝ := -Real.log (3 / 2 * (1 - q))

end Network

end RootBlob.Process
