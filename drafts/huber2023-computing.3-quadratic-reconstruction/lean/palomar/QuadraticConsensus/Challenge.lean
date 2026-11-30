import Mathlib

open scoped BigOperators
noncomputable section

/-! Standalone challenge. Only its target proofs are intentionally open. -/

-- BEGIN SHARED DEFINITIONS
namespace QuadraticConsensus

/-- Literal bitset data; vertices are the distinct indexed input set pairs. -/
structure Data (n m : ℕ) where
  S : Fin m → Finset (Fin n)
  H : Fin m → Finset (Fin n)

def cluster {n m : ℕ} (d : Data n m) (v : Fin m) := d.S v ∪ d.H v

def rawLT {n m : ℕ} (d : Data n m) (u v : Fin m) : Prop :=
  cluster d u ⊆ d.S v ∨ cluster d u ⊆ d.H v ∨
    (d.S u ⊆ d.S v ∧ d.S u ≠ d.S v ∧ d.H u = d.H v ∧ (d.H u).Nonempty)

/-- Definition 8 of the source, with its distinct-pair requirement. -/
def below {n m : ℕ} (d : Data n m) (u v : Fin m) : Prop := u ≠ v ∧ rawLT d u v

def exactlyOne (a b c e : Prop) : Prop :=
  (a ∧ ¬b ∧ ¬c ∧ ¬e) ∨ (b ∧ ¬a ∧ ¬c ∧ ¬e) ∨
    (c ∧ ¬a ∧ ¬b ∧ ¬e) ∨ (e ∧ ¬a ∧ ¬b ∧ ¬c)

/-- The literal NC1--NC5 input conditions, not an assumed graph certificate. -/
structure Valid {n m : ℕ} (d : Data n m) : Prop where
  nonempty : ∀ v, (d.S v).Nonempty
  disjoint : ∀ v, Disjoint (d.S v) (d.H v)
  separate : ∀ u v, d.S u = d.S v → d.H u = d.H v → u = v
  nc1 : ∃ r, d.S r = Finset.univ ∧ d.H r = ∅
  nc2 : ∀ x : Fin n, ∃ v, d.S v = {x} ∧ d.H v = ∅
  nc3 : ∀ v, (d.H v).Nonempty → ∃ h, d.S h = d.H v ∧ d.H h = ∅
  nc4 : ∀ u v, u ≠ v → exactlyOne (below d u v) (below d v u)
    (Disjoint (cluster d u) (cluster d v))
    (Disjoint (d.S u) (d.S v) ∧ d.H u = d.H v ∧ (d.H u).Nonempty)
  nc5 : ∀ u v w, (d.H u).Nonempty → d.H u = d.H v → d.H v = d.H w →
    Disjoint (d.S u) (d.S v) →
    ¬ (d.S u ∪ d.S v ⊆ d.S w ∨ Disjoint (d.S u ∪ d.S v) (d.S w))

def strictBelow {n m : ℕ} (d : Data n m) (u v : Fin m) : Prop :=
  below d u v ∧ d.S u ⊆ d.S v

def next {n m : ℕ} (d : Data n m) (u v : Fin m) : Prop :=
  strictBelow d u v ∧ ∀ w, strictBelow d u w → strictBelow d w v → False

def cover {n m : ℕ} (d : Data n m) (u v : Fin m) : Prop :=
  below d u v ∧ ∀ w, below d u w → below d w v → False

def isHead {n m : ℕ} (d : Data n m) (h : Fin m) : Prop :=
  d.H h = ∅ ∧ ∃ p, d.H p = d.S h

def fibreMinimal {n m : ℕ} (d : Data n m) (p : Fin m) : Prop :=
  (d.H p).Nonempty ∧ ∀ q, d.H q = d.H p → ¬ strictBelow d q p

def outsideNext {n m : ℕ} (d : Data n m) (p u : Fin m) : Prop :=
  below d p u ∧ d.H u ≠ d.H p ∧
    ∀ r, below d p r → below d r u → d.H r ≠ d.H p → False

/-- Actual arc relation of the source Hasse graph plus its one-side completion.
    The child is written second, as in the directed network. -/
def sourceArc {n m : ℕ} (d : Data n m) (u v : Fin m) : Prop :=
  cover d v u ∨
    (d.H v = ∅ ∧ ∃ p, cover d v p ∧ (∀ q, cover d v q → q = p) ∧
      d.H p = d.S v ∧ (d.H p).Nonempty ∧ outsideNext d p u)

/-- Algorithm 3's literal unique-parent guard; the nonempty/head guards in
    `sourceArc` are consequences of validity and are proved redundant. -/
def literalSourceArc {n m : ℕ} (d : Data n m) (u v : Fin m) : Prop :=
  cover d v u ∨ ∃ p, cover d v p ∧ (∀ q, cover d v q → q = p) ∧
    d.H p = d.S v ∧ outsideNext d p u

def keyLess {n m : ℕ} (d : Data n m) (u v : Fin m) : Prop :=
  (d.S u).card < (d.S v).card ∨
    ((d.S u).card = (d.S v).card ∧ (d.H u).card < (d.H v).card)

def keyLE {n m : ℕ} (d : Data n m) (u v : Fin m) : Prop :=
  (d.S u).card < (d.S v).card ∨
    ((d.S u).card = (d.S v).card ∧ (d.H u).card ≤ (d.H v).card)

/-- Index order is decreasing lexicographic (|S|,|H|); ties may be arbitrary. -/
def Sorted {n m : ℕ} (d : Data n m) : Prop :=
  ∀ u v, u.val < v.val → keyLE d v u

/-- Exactly the state of one taxon pointer after k scan iterations. -/
def lastSeen {n m : ℕ} (d : Data n m) (x : Fin n) : ℕ → Option (Fin m)
  | 0 => none
  | k+1 => if hk : k < m then
      if x ∈ d.S ⟨k,hk⟩ then some ⟨k,hk⟩ else lastSeen d x k
    else lastSeen d x k

def representative {n m : ℕ} (d : Data n m) (hd : Valid d) (v : Fin m) : Fin n :=
  (d.S v).min' (hd.nonempty v)

def parent {n m : ℕ} (d : Data n m) (hd : Valid d) (v : Fin m) : Option (Fin m) :=
  lastSeen d (representative d hd v) v.val

def marked {n m : ℕ} (d : Data n m) (hd : Valid d) (q : Fin m) : Prop :=
  ∃ p, (d.H p).Nonempty ∧ d.H p = d.H q ∧ parent d hd p = some q

def minima {n m : ℕ} (d : Data n m) (hd : Valid d) (h : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun p => d.H h = ∅ ∧ d.H p = d.S h ∧
    (d.H p).Nonempty ∧ ¬ marked d hd p

def fastHasse {n m : ℕ} (d : Data n m) (hd : Valid d) (u v : Fin m) : Prop :=
  u ∈ minima d hd v ∨ ((minima d hd v) = ∅ ∧ parent d hd v = some u)

/-- Literal output edges: fibre minima plus the parent edge unless two sides exist. -/
def fastArc {n m : ℕ} (d : Data n m) (hd : Valid d) (u v : Fin m) : Prop :=
  u ∈ minima d hd v ∨
    (parent d hd v = some u ∧ (minima d hd v).card ≤ 1)

end QuadraticConsensus

namespace QuadraticConsensus
variable {n m : ℕ}

/-- Exact number of assignment operations last[y] := p in the scan. -/
def pointerWrites (d : Data n m) : ℕ := ∑ p : Fin m, (d.S p).card

/-- The size parameter charged by the phase-by-phase algorithm analysis. -/
def reconstructionBudget (n m : ℕ) : ℕ := m*n + m + n

/-- The original O(t*n^2) encoding/filtering term plus the replacement budget. -/
def consensusBudget (t n m : ℕ) : ℕ := t*n*n + reconstructionBudget n m


end QuadraticConsensus
-- END SHARED DEFINITIONS

namespace QuadraticConsensusChallenge
open QuadraticConsensus
variable {n m : ℕ}

theorem parent_iff_next (d : Data n m) (hd : Valid d) (hs : Sorted d) (u v : Fin m) :
    parent d hd u = some v ↔ next d u v := by
  sorry

theorem representative_independent (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (u : Fin m) (x : Fin n) (hx : x ∈ d.S u) :
    lastSeen d x u.val = parent d hd u := by
  sorry

theorem head_cover_iff (d : Data n m) (hd : Valid d) {h p : Fin m} (hh : isHead d h) :
    cover d h p ↔ d.H p = d.S h ∧ fibreMinimal d p := by
  sorry

theorem nonhead_cover_iff (d : Data n m) (hd : Valid d) {p q : Fin m} (hp : ¬ isHead d p) :
    cover d p q ↔ next d p q := by
  sorry

theorem unmarked_iff_minimal (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (q : Fin m) (hq : (d.H q).Nonempty) :
    ¬ marked d hd q ↔ fibreMinimal d q := by
  sorry

theorem minima_at_most_two (d : Data n m) (hd : Valid d) (hs : Sorted d) (h : Fin m) :
    (minima d hd h).card ≤ 2 := by
  sorry

theorem outsideNext_iff_next (d : Data n m) (hd : Valid d) {h p u : Fin m}
    (hh : d.H h = ∅) (hp : d.H p = d.S h) (hn : (d.H p).Nonempty) :
    outsideNext d p u ↔ next d h u := by
  sorry

theorem exact_directed_graph (d : Data n m) (hd : Valid d) (hs : Sorted d) :
    fastArc d hd = sourceArc d := by
  sorry

theorem exact_source_algorithm3 (d : Data n m) (hd : Valid d) (hs : Sorted d) :
    fastArc d hd = literalSourceArc d := by
  sorry

theorem pointer_writes_bound (d : Data n m) :
    pointerWrites d ≤ m*n := by
  sorry

theorem quadratic_budget (hn : 1 ≤ n) (hm : m ≤ 3*n) :
    reconstructionBudget n m ≤ 7*n*n := by
  sorry

theorem consensus_budget_bound {t : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) (hm : m ≤ 3*n) :
    consensusBudget t n m ≤ 8*t*n*n := by
  sorry

end QuadraticConsensusChallenge
