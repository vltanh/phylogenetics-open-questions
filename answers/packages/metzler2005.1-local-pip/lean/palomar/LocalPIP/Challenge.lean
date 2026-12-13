import Mathlib

set_option autoImplicit false

namespace LocalPIPChallenge

open scoped BigOperators

structure Edge (S : Type*) where
  survive : ℝ
  substitution : S → S → ℝ

structure Message (S : Type*) where
  alive : S → ℝ
  absent : Bool
  intensity : ℝ

noncomputable def avg {S : Type*} [Fintype S] (π f : S → ℝ) : ℝ :=
  ∑ a, π a * f a

noncomputable def gapIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

noncomputable def transport {S : Type*} [Fintype S] (edge : Edge S)
    (message : Message S) (a : S) : ℝ :=
  edge.survive * (∑ b, edge.substitution a b * message.alive b) +
    (1 - edge.survive) * gapIndicator message.absent

noncomputable def combine {S : Type*} [Fintype S] (π : S → ℝ) (μ : ℝ)
    (left : Edge S) (f : Message S) (right : Edge S) (g : Message S) : Message S where
  alive := fun a => transport left f a * transport right g a
  absent := f.absent && g.absent
  intensity :=
    let l := (1 - left.survive) / μ
    let r := (1 - right.survive) / μ
    match f.absent, g.absent with
    | true, true => f.intensity + l * (1 - avg π f.alive) +
        g.intensity + r * (1 - avg π g.alive)
    | false, true => f.intensity + l * avg π f.alive
    | true, false => g.intensity + r * avg π g.alive
    | false, false => 0

inductive Tree (L S : Type*) where
  | leaf (label : L)
  | node (leftEdge : Edge S) (left : Tree L S)
      (rightEdge : Edge S) (right : Tree L S)

def graft {L L' S : Type*} (arms : L → Tree L' S) : Tree L S → Tree L' S
  | .leaf label => arms label
  | .node es l et r => .node es (graft arms l) et (graft arms r)

noncomputable def evaluate {L S : Type*} [Fintype S] (π : S → ℝ) (μ : ℝ)
    (leafMessage : L → Message S) : Tree L S → Message S
  | .leaf label => leafMessage label
  | .node es l et r => combine π μ es (evaluate π μ leafMessage l) et (evaluate π μ leafMessage r)

noncomputable def rootContribution {S : Type*} [Fintype S] (π : S → ℝ) (μ : ℝ)
    (f : Message S) : ℝ :=
  f.intensity + (if f.absent then 1 - avg π f.alive else avg π f.alive) / μ

noncomputable def edgeContribution {S : Type*} [Fintype S] (π : S → ℝ)
    (es : Edge S) (f g : Message S) : ℝ :=
  es.survive * (∑ a, ∑ b, π a * es.substitution a b * f.alive a * g.alive b) +
    (1 - es.survive) * (gapIndicator g.absent * avg π f.alive +
      gapIndicator f.absent * avg π g.alive)

noncomputable def poisson («λ» A : ℝ) (m : ℕ) (product : ℝ) : ℝ :=
  Real.exp (-«λ» * A) * «λ»^m * product / (m.factorial : ℝ)

noncomputable def phi (m : ℕ) : ℝ :=
  Real.exp (-(m : ℝ)) * (m : ℝ)^m / (m.factorial : ℝ)

abbrev Positions := Fin 4 → ℕ
abbrev Mask := Finset (Fin 4)

def advance (p : Positions) (mask : Mask) : Positions :=
  fun i => p i + if i ∈ mask then 1 else 0

def endAt (start : Positions) (moves : List Mask) : Positions :=
  moves.foldl advance start

def Uses (targets : Positions) (moves : List Mask) : Prop :=
  (∀ mask ∈ moves, mask.Nonempty) ∧ endAt (fun _ => 0) moves = targets

noncomputable def minimum (targets : Positions) : ℕ :=
  Finset.univ.sup targets

def maximum (targets : Positions) : ℕ :=
  ∑ i, targets i

noncomputable def allWords : ℕ → Finset (List Mask)
  | 0 => {[]}
  | n+1 => ((Finset.univ : Finset Mask).erase ∅).biUnion
      (fun mask => (allWords n).image (List.cons mask))

noncomputable def scorePath (step : Positions → Mask → ℝ) (start : Positions) :
    List Mask → ℝ
  | [] => 1
  | a :: rest => step (advance start a) a * scorePath step (advance start a) rest

noncomputable def zeroMax (values : Finset ℝ) : ℝ :=
  (insert 0 values).max' (Finset.insert_nonempty _ _)

noncomputable def exactWidth (step : Positions → Mask → ℝ)
    (src dst : Positions) (width : ℕ) : ℝ :=
  zeroMax (((allWords width).filter (fun p => endAt src p = dst)).image (scorePath step src))

structure Candidate (X : Type*) where
  width : X → ℕ
  product : X → ℝ

noncomputable def localValue {X : Type*} (c : Candidate X) (x : X) : ℝ :=
  c.product x * phi (c.width x)

def ValidPanel {X : Type*} (panel : Finset X) (c : Candidate X) (l u : ℕ) : Prop :=
  0 < l ∧ ∀ x ∈ panel, l ≤ c.width x ∧ c.width x ≤ u ∧ 0 ≤ c.product x


open scoped BigOperators

/-- Proposition 1, cached boundary messages give the whole rooted likelihood message. -/
theorem cached_core {L L' S : Type*} [Fintype S] (π : S → ℝ) (μ : ℝ)
    (arms : L → Tree L' S) (messages : L' → Message S) (core : Tree L S) :
    evaluate π μ messages (graft arms core) =
      evaluate π μ (fun label => evaluate π μ messages (arms label)) core := by
  sorry

/-- Section 2, reversible edge terms are symmetric in the two root choices. -/
theorem reversible_edge {S : Type*} [Fintype S] (π : S → ℝ)
    (es : Edge S) (f g : Message S)
    (balance : ∀ a b, π a * es.substitution a b = π b * es.substitution b a) :
    edgeContribution π es f g = edgeContribution π es g f := by
  sorry

/-- Equation (3), maximizing the global insertion rate. -/
theorem insertion_profile (A product «λ» : ℝ) (m : ℕ)
    (hA : 0 < A) (hprod : 0 ≤ product) (hn : 0 < m) («hλ» : 0 ≤ «λ») :
    poisson «λ» A m product ≤ poisson ((m : ℝ) / A) A m product ∧
      poisson ((m : ℝ) / A) A m product = phi m * (product / A^m) := by
  sorry

/-- Equation (2), every feasible width lies between the two indicated extremes. -/
theorem width_range (targets : Positions) (moves : List Mask) (h : Uses targets moves) :
    minimum targets ≤ moves.length ∧ moves.length ≤ maximum targets ∧
      maximum targets ≤ 4 * minimum targets := by
  sorry

/-- Theorem 2, the width penalty decreases and its square-root-scaled version increases. -/
theorem phi_comparison (l m : ℕ) (hl : 0 < l) (hlm : l ≤ m) :
    phi m ≤ phi l ∧
      phi l * Real.sqrt (l : ℝ) ≤ phi m * Real.sqrt (m : ℝ) := by
  sorry

/-- Theorem 2, the fast score brackets the optimum and guarantees the stated fraction. -/
theorem product_optimizer {X : Type*} (panel : Finset X) (c : Candidate X) (l u : ℕ)
    (valid : ValidPanel panel c l u) (picked optimal : X)
    (hp : picked ∈ panel) (ho : optimal ∈ panel)
    (bestProduct : ∀ x ∈ panel, c.product x ≤ c.product picked)
    (bestValue : ∀ x ∈ panel, localValue c x ≤ localValue c optimal) :
    localValue c picked ≤ localValue c optimal ∧
    localValue c optimal ≤ phi l * c.product picked ∧
      Real.sqrt ((l : ℝ) / u) * localValue c optimal ≤ localValue c picked := by
  sorry

/-- Theorem 2, compare a collection of independently optimized tree candidates. -/
theorem panel_optimizer {T X : Type*} (trees : Finset T) (panel : T → Finset X)
    (c : T → Candidate X) (l u : ℕ) (picked : T → X) (best : T)
    (valid : ∀ t ∈ trees, ValidPanel (panel t) (c t) l u)
    (hb : best ∈ trees)
    (hp : ∀ t ∈ trees, picked t ∈ panel t)
    (bestProduct : ∀ t ∈ trees, ∀ x ∈ panel t, (c t).product x ≤ (c t).product (picked t))
    (bestFast : ∀ t ∈ trees, localValue (c t) (picked t) ≤ localValue (c best) (picked best)) :
    ∀ t ∈ trees, ∀ x ∈ panel t,
      Real.sqrt ((l : ℝ) / u) * localValue (c t) x ≤ localValue (c best) (picked best) := by
  sorry

/-- Section 3, the inexpensive upper bound can discard candidates. -/
theorem skip_certificate {X : Type*} (panel : Finset X) (c : Candidate X)
    (l u : ℕ) (valid : ValidPanel panel c l u) (best : X) (hb : best ∈ panel)
    (bestProduct : ∀ x ∈ panel, c.product x ≤ c.product best)
    (incumbent : ℝ) (h : phi l * c.product best ≤ incumbent) :
    ∀ x ∈ panel, localValue c x ≤ incumbent := by
  sorry

/-- Section 3, the width-aware max-product recurrence by first move. -/
theorem counted_recursion (step : Positions → Mask → ℝ) (src dst : Positions) (m : ℕ)
    (hn : ∀ p mask, 0 ≤ step p mask) :
    exactWidth step src dst (m+1) =
      zeroMax (((Finset.univ : Finset Mask).erase ∅).image (fun mask =>
        step (advance src mask) mask * exactWidth step (advance src mask) dst m)) := by
  sorry

/-- Section 4, the exact profiled likelihood ratio for the improving joint move. -/
theorem joint_witness_ratio :
    1 < (30451579620506690688 / 58531770912275991475 : ℝ) * Real.exp 1 := by
  sorry

end LocalPIPChallenge
