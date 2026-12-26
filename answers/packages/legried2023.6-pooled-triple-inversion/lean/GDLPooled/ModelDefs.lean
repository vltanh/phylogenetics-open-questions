module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import GDLPooled.AlgebraDefs
public import GDLPooled.RateDefs

@[expose] public section

namespace GDLPooled

open scoped ENNReal
open CompleteLattice

noncomputable section

/-- A discrete probability law, expressed directly by nonnegative count weights. -/
structure DiscreteLaw (α : Type*) where
  weight : α → ℝ≥0∞
  normalized : ∑' a, weight a = 1

namespace DiscreteLaw

variable {α β : Type*}

def expect (p : DiscreteLaw α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, p.weight a * f a

def pure (a : α) : DiscreteLaw α := by
  classical
  exact ⟨fun b => if b = a then 1 else 0, by simp⟩

def bind (p : DiscreteLaw α) (q : α → DiscreteLaw β) : DiscreteLaw β where
  weight b := ∑' a, p.weight a * (q a).weight b
  normalized := by
    rw [tsum_comm]
    simp only [ENNReal.tsum_mul_left, DiscreteLaw.normalized, mul_one]

def map (p : DiscreteLaw α) (f : α → β) : DiscreteLaw β :=
  p.bind (fun a => pure (f a))

def supports (p : DiscreteLaw α) (P : α → Prop) : Prop :=
  ∀ a, p.weight a ≠ 0 → P a
def independent (p : DiscreteLaw α) (q : DiscreteLaw β) : DiscreteLaw (α × β) :=
  p.bind (fun a => q.map (fun b => (a, b)))
end DiscreteLaw

def countMoment (p : DiscreteLaw ℕ) (k : ℕ) : ℝ≥0∞ :=
  p.expect (fun n => (n : ℝ≥0∞) ^ k)

/-- The law of the sum of `n` independent counts with one-lineage law `p`. -/
def progeny (p : DiscreteLaw ℕ) : ℕ → DiscreteLaw ℕ
  | 0 => DiscreteLaw.pure 0
  | n + 1 => p.bind (fun x => (progeny p n).map (fun y => x + y))

/-- Number of ordered unequal pairs from `n` ancestral lineages. -/
def pairCoeff : ℕ → ℕ
  | 0 => 0
  | n + 1 => pairCoeff n + 2 * n

/-- Twice the number of three-element lineage subsets. -/
def cherryCoeff : ℕ → ℕ
  | 0 => 0
  | n + 1 => cherryCoeff n + pairCoeff n

/-- One discordant rooted topology's symmetrized ancestral coefficient. -/
def discordCoeff (n : ℕ) : ℕ := cherryCoeff n + pairCoeff n

/-- Leaf counts and the counts of the three rooted, singly labelled triple topologies. -/
structure TripleCounts where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : ℕ
  ac : ℕ
  bc : ℕ

namespace TripleCounts

def zero : TripleCounts := ⟨0, 0, 0, 0, 0, 0⟩

/-- Within one lineage at the `AB | C` species split, all triples have cherry `AB`. -/
def tip (a b c : ℕ) : TripleCounts := ⟨a, b, c, a * b * c, 0, 0⟩

/-- Exact counting at a binary ancestral gene-tree node: each new triple has
two leaves in one child and one leaf in the other child. -/
def join (l r : TripleCounts) : TripleCounts where
  a := l.a + r.a
  b := l.b + r.b
  c := l.c + r.c
  ab := l.ab + r.ab + (l.a * l.b) * r.c + l.c * (r.a * r.b)
  ac := l.ac + r.ac + (l.a * l.c) * r.b + l.b * (r.a * r.c)
  bc := l.bc + r.bc + (l.b * l.c) * r.a + l.a * (r.b * r.c)

def complete (s : TripleCounts) : Prop := s.ab + s.ac + s.bc = s.a * s.b * s.c
end TripleCounts

/-- An arbitrary binary genealogy of the ancestral lineages; empty subtrees
are permitted so that extinction needs no separate conditioning. -/
inductive Stem where
  | empty
  | tip
  | join (left right : Stem)

def Stem.size : Stem → ℕ
  | .empty => 0
  | .tip => 1
  | .join l r => l.size + r.size

/-- Draw one independent descendant block at each surviving ancestral tip. -/
def stemLaw (p : DiscreteLaw TripleCounts) : Stem → DiscreteLaw TripleCounts
  | .empty => DiscreteLaw.pure TripleCounts.zero
  | .tip => p
  | .join l r => ((DiscreteLaw.independent (stemLaw p l) (stemLaw p r))).map
      (fun s => TripleCounts.join s.1 s.2)

/-- Actual count sampling on `((A,B),C)`: draw the number of copies at the
`A | B` split, then their independent terminal descendants. -/
def blockLaw (internal a b c : DiscreteLaw ℕ) : DiscreteLaw TripleCounts :=
  internal.bind (fun n =>
    (progeny a n).bind (fun na =>
      (progeny b n).bind (fun nb =>
        c.map (fun nc => TripleCounts.tip na nb nc))))

/-- A finite-dimensional summary of exactly the moments required by the
gene-tree counting recursion. The definition is valid over any commutative semiring. -/
structure TripleMoments (R : Type*) where
  a : R
  b : R
  c : R
  pairAB : R
  pairAC : R
  pairBC : R
  ab : R
  ac : R
  bc : R

namespace TripleMoments

variable {R : Type*} [CommSemiring R]

def zero : TripleMoments R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def tip (a b c v : R) : TripleMoments R :=
  ⟨a, b, c, v, a * c, b * c, v * c, 0, 0⟩

def join (l r : TripleMoments R) : TripleMoments R where
  a := l.a + r.a
  b := l.b + r.b
  c := l.c + r.c
  pairAB := l.pairAB + r.pairAB + l.a * r.b + l.b * r.a
  pairAC := l.pairAC + r.pairAC + l.a * r.c + l.c * r.a
  pairBC := l.pairBC + r.pairBC + l.b * r.c + l.c * r.b
  ab := l.ab + r.ab + l.pairAB * r.c + l.c * r.pairAB
  ac := l.ac + r.ac + l.pairAC * r.b + l.b * r.pairAC
  bc := l.bc + r.bc + l.pairBC * r.a + l.a * r.pairBC

def closed (n : ℕ) (a b c v : R) : TripleMoments R where
  a := n * a
  b := n * b
  c := n * c
  pairAB := n * v + pairCoeff n * a * b
  pairAC := (n : R) ^ 2 * a * c
  pairBC := (n : R) ^ 2 * b * c
  ab := (n : R) ^ 2 * v * c + cherryCoeff n * a * b * c
  ac := discordCoeff n * a * b * c
  bc := discordCoeff n * a * b * c
end TripleMoments

def summarize (p : DiscreteLaw TripleCounts) : TripleMoments ℝ≥0∞ where
  a := p.expect (fun s => s.a)
  b := p.expect (fun s => s.b)
  c := p.expect (fun s => s.c)
  pairAB := p.expect (fun s => (s.a : ℝ≥0∞) * s.b)
  pairAC := p.expect (fun s => (s.a : ℝ≥0∞) * s.c)
  pairBC := p.expect (fun s => (s.b : ℝ≥0∞) * s.c)
  ab := p.expect (fun s => s.ab)
  ac := p.expect (fun s => s.ac)
  bc := p.expect (fun s => s.bc)

/-- Weighted ancestral-count moments. `w = 1` gives ordinary pooling;
nonconstant weights cover external-copy multiplicities. -/
def rootMoment (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  root.expect (fun t => w t * (t.size : ℝ≥0∞) ^ k)

def rootCherry (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) : ℝ≥0∞ :=
  root.expect (fun t => w t * cherryCoeff t.size)

def rootDiscord (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) : ℝ≥0∞ :=
  root.expect (fun t => w t * discordCoeff t.size)

/-- A count-law experiment on `((A,B),C)`, including an arbitrary distribution
of ancestral genealogies and an optional nonnegative pooling weight. -/
structure TripleExperiment where
  root : DiscreteLaw Stem
  weight : Stem → ℝ≥0∞
  internal : DiscreteLaw ℕ
  terminalA : DiscreteLaw ℕ
  terminalB : DiscreteLaw ℕ
  terminalC : DiscreteLaw ℕ

namespace TripleExperiment

def block (e : TripleExperiment) : DiscreteLaw TripleCounts :=
  blockLaw e.internal e.terminalA e.terminalB e.terminalC

def score (e : TripleExperiment) (f : TripleCounts → ℕ) : ℝ≥0∞ :=
  e.root.expect (fun t => e.weight t * (stemLaw e.block t).expect (fun s => (f s : ℝ≥0∞)))

def total (e : TripleExperiment) : ℝ≥0∞ :=
  e.root.expect (fun t => e.weight t *
    (stemLaw e.block t).expect (fun s => (s.a : ℝ≥0∞) * s.b * s.c))

def moment (e : TripleExperiment) (k : ℕ) : ℝ :=
  (rootMoment e.root e.weight k).toReal

def mean (e : TripleExperiment) : ℝ := (countMoment e.internal 1).toReal

def second (e : TripleExperiment) : ℝ := (countMoment e.internal 2).toReal

def terminalFactor (e : TripleExperiment) : ℝ :=
  (countMoment e.terminalA 1).toReal * (countMoment e.terminalB 1).toReal *
    (countMoment e.terminalC 1).toReal

def dispersion (e : TripleExperiment) : ℝ := e.second / e.mean ^ 2 - 1

def discordance (e : TripleExperiment) : ℝ := (e.score TripleCounts.ac).toReal / e.total.toReal

def concordance (e : TripleExperiment) : ℝ := (e.score TripleCounts.ab).toReal / e.total.toReal

def Finite (e : TripleExperiment) : Prop :=
  rootMoment e.root e.weight 3 ≠ ∞ ∧ countMoment e.internal 2 ≠ ∞ ∧
    countMoment e.terminalA 1 ≠ ∞ ∧ countMoment e.terminalB 1 ≠ ∞ ∧
    countMoment e.terminalC 1 ≠ ∞
def signal (e : TripleExperiment) : ℝ := e.concordance - e.discordance
end TripleExperiment


/-- The explicit zero-modified geometric count law in the published GDL model. -/
def geometricWeight (p q : ℝ) : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal p
  | n + 1 => ENNReal.ofReal ((1 - p) * (1 - q) * q ^ n)

def IsGeometric (law : DiscreteLaw ℕ) (p q : ℝ) : Prop :=
  ∀ n, law.weight n = geometricWeight p q n

end

end GDLPooled
