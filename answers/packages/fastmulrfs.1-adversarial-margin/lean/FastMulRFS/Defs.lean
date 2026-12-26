module
public import Mathlib

@[expose] public section

/-!
Pure definitions for exact RF split scores, finite independent categorical laws,
and the four-taxon duplication-only examples. No research theorem is imported.
-/

namespace FastMulRFS

noncomputable section

open scoped BigOperators

variable {β : Type*} [DecidableEq β]

/-- A compressed family: its finite split set and restriction of complete splits.
For actual taxon splits, `project` intersects both blocks with the family's taxa. -/
structure Observation (β : Type*) [DecidableEq β] where
  project : β → β
  splits : Finset β

def score (A : Finset β) (o : Observation β) : ℕ :=
  ((A.image o.project) ∩ o.splits).card

def Compatible (A : Finset β) (o : Observation β) : Prop :=
  o.splits ⊆ A.image o.project

def Complete (o : Observation β) : Prop := o.project = id

def FullWitness (A : Finset β) (o : Observation β) : Prop :=
  Complete o ∧ o.splits = A

def SplitWitness (A : Finset β) (o : Observation β) (s : β) : Prop :=
  Complete o ∧ Compatible A o ∧ s ∈ o.splits

noncomputable def indicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

noncomputable def profileScore {ι : Type*} (I : Finset ι)
    (w : ι → ℝ) (o : ι → Observation β) (A : Finset β) : ℝ :=
  ∑ i ∈ I, w i * (score A (o i) : ℝ)

noncomputable def fullMass {ι : Type*} (I : Finset ι)
    (w : ι → ℝ) (o : ι → Observation β) (A : Finset β) : ℝ :=
  ∑ i ∈ I, w i * indicator (FullWitness A (o i))

noncomputable def badMass {ι : Type*} (I : Finset ι)
    (w : ι → ℝ) (o : ι → Observation β) (A : Finset β) : ℝ :=
  ∑ i ∈ I, w i * indicator (¬ Compatible A (o i))

noncomputable def splitMass {ι : Type*} (I : Finset ι)
    (w : ι → ℝ) (o : ι → Observation β) (A : Finset β) (s : β) : ℝ :=
  ∑ i ∈ I, w i * indicator (SplitWitness A (o i) s)

/-- Search-space requirement used by the published algorithm: all splits of
complete compressed families are available. Additional splits are allowed. -/
def ContainsComplete {ι : Type*} (I : Finset ι) (o : ι → Observation β)
    («Σ» : Finset β) : Prop :=
  ∀ i ∈ I, Complete (o i) → (o i).splits ⊆ «Σ»

inductive Outcome where
  | good | neutral | bad
  deriving DecidableEq, Fintype

/-- Independent per-gene categorical probabilities; neutral mass is 1-p-q. -/
structure Rates where
  p : ℝ
  q : ℝ

def Rates.Valid (r : Rates) : Prop := 0 ≤ r.p ∧ 0 ≤ r.q ∧ r.p + r.q ≤ 1

def outcomeMass (r : Rates) : Outcome → ℝ
  | .good => r.p
  | .neutral => 1 - r.p - r.q
  | .bad => r.q

def increment : Outcome → ℤ
  | .good => 1
  | .neutral => 0
  | .bad => -1

def walk : List Outcome → ℤ
  | [] => 0
  | a :: as => increment a + walk as

/-- Expectation over the exact finite product distribution, defined recursively.
It allows different rates at every gene. -/
def expectation : List Rates → (List Outcome → ℝ) → ℝ
  | [], f => f []
  | r :: rs, f => r.p * expectation rs (fun as => f (.good :: as)) +
      (1 - r.p - r.q) * expectation rs (fun as => f (.neutral :: as)) +
      r.q * expectation rs (fun as => f (.bad :: as))

noncomputable def tail (rs : List Rates) (a : ℤ) : ℝ :=
  expectation rs (fun xs => indicator (a + walk xs ≤ 0))

def factor (r : Rates) (z : ℝ) : ℝ := 1 - r.p - r.q + r.p * z + r.q / z

def moment (rs : List Rates) (z : ℝ) : ℝ := (rs.map (fun r => factor r z)).prod

noncomputable def iidFailure (p q : ℝ) (m : ℕ) : ℝ :=
  tail (List.replicate m ⟨p,q⟩) 0

/-- A pair of nonnegative probabilities with positive good-minus-bad drift.
The square-root-free tilt proves geometric decay for every p>q, including q=0. -/
def rationalTilt (p q : ℝ) : ℝ := (p + q) / (2 * p)

def rationalFactor (p q : ℝ) : ℝ := 1 - (p - q)^2 / (2 * (p + q))

/-- Exact unrooted internal splits from a rooted binary multree. -/
inductive GeneTree (α : Type*) where
  | leaf : α → GeneTree α
  | fork : GeneTree α → GeneTree α → GeneTree α
  deriving DecidableEq

namespace GeneTree

def leaves {α : Type*} : GeneTree α → Multiset α
  | .leaf a => {a}
  | .fork l r => leaves l + leaves r

/-- Bags below every edge; the root bag is deliberately omitted. -/
def clades {α : Type*} : GeneTree α → List (Multiset α)
  | .leaf _ => []
  | .fork l r => leaves l :: leaves r :: (clades l ++ clades r)

def splits {α : Type*} [DecidableEq α] (t : GeneTree α) : Finset (Finset (Finset α)) :=
  ((clades t).filterMap fun c =>
    let A := c.toFinset
    let B := (leaves t - c).toFinset
    if Disjoint A B ∧ 2 ≤ A.card ∧ 2 ≤ B.card then some ({A,B} : Finset (Finset α)) else none).toFinset

end GeneTree

def species0 : GeneTree (Fin 4) := .fork (.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)
def species1 : GeneTree (Fin 4) := .fork (.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)
def clade0 : GeneTree (Fin 4) := .fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)
def clade1 : GeneTree (Fin 4) := .fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1)
/-- One duplication on the edge ancestral to a,b,c, with both copies retained. -/
def hidden0 : GeneTree (Fin 4) := .fork (.fork clade0 clade0) (.leaf 3)
def hidden1 : GeneTree (Fin 4) := .fork (.fork clade1 clade1) (.leaf 3)
/-- One duplication on the same edge, followed by complementary losses. -/
def misleading0 : GeneTree (Fin 4) := .fork (.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)

def cleanProbability (i : ℕ) : ℝ := 1 / ((i : ℝ) + 2)^2

def noWitnessProbability (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, (1 - cleanProbability i)

/-- Category is determined by the actual compressed observation. -/
noncomputable def category (A : Finset β) (o : Observation β) : Outcome := by
  classical
  exact if FullWitness A o then .good else if Compatible A o then .neutral else .bad

noncomputable def listScore {Ω : Type*} (obs : Ω → Observation β)
    (A : Finset β) (xs : List Ω) : ℝ :=
  (xs.map (fun x => (score A (obs x) : ℝ))).sum

/-- A finite law on actual family observations, with independence implemented
by the product-expectation recursion below. Compression makes the observation
space finite for a fixed finite species set. -/
structure FamilyLaw (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

noncomputable def familyExpectation {Ω : Type*} [Fintype Ω] :
    List (FamilyLaw Ω) → (List Ω → ℝ) → ℝ
  | [], f => f []
  | μ :: μs, f => ∑ x, μ.mass x * familyExpectation μs (fun xs => f (x::xs))

noncomputable def categoricalRates {Ω : Type*} [Fintype Ω]
    (μ : FamilyLaw Ω) (cat : Ω → Outcome) : Rates := by
  classical
  exact ⟨∑ x, if cat x = .good then μ.mass x else 0,
         ∑ x, if cat x = .bad then μ.mass x else 0⟩

namespace GeneTree

def map {α γ : Type*} (f : α → γ) : GeneTree α → GeneTree γ
  | .leaf a => .leaf (f a)
  | .fork l r => .fork (map f l) (map f r)

/-- Delete designated gene copies and suppress the resulting unary vertices. -/
def prune {α : Type*} (keep : α → Bool) : GeneTree α → Option (GeneTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .fork l r => match prune keep l, prune keep r with
    | none, none => none
    | some x, none => some x
    | none, some y => some y
    | some x, some y => some (.fork x y)

end GeneTree

def taggedDuplication : GeneTree (Fin 4 × Bool) :=
  .fork (.fork (GeneTree.map (fun a => (a,false)) clade0)
    (GeneTree.map (fun a => (a,true)) clade0)) (.leaf (3,false))

def retainComplementary (x : Fin 4 × Bool) : Bool :=
  decide (x.1 = 3 ∨ (x.2 = false ∧ (x.1 = 0 ∨ x.1 = 2)) ∨ (x.2 = true ∧ x.1 = 1))

/-- Three observable compressed states: T0, T1, and the common star. -/
def worldMass (j : Fin 2) (i : ℕ) (s : Fin 3) : ℝ :=
  if s.val = 2 then 1-cleanProbability i
  else if s.val = j.val then cleanProbability i else 0

noncomputable def commonRisk {Ω : Type*} [Fintype Ω]
    (μ : FamilyLaw Ω) (success : Ω → ℝ) : ℝ :=
  ∑ x, μ.mass x * (1-success x)

/-- Normalized independent nonidentical law; these inline proofs establish only
nonnegativity and total mass of the model definition. -/
noncomputable def worldLaw (j : Fin 2) (m : ℕ) : FamilyLaw (Fin m → Fin 3) where
  mass xs := ∏ i : Fin m, worldMass j i (xs i)
  nonneg xs := by
    apply Finset.prod_nonneg
    intro i _
    have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hd : 1 < ((i : ℕ) + 2 : ℝ)^2 := by nlinarith
    have hp : 0 < cleanProbability i ∧ cleanProbability i < 1 := by
      unfold cleanProbability
      exact ⟨div_pos (by norm_num) (by positivity), (div_lt_one (by positivity)).mpr hd⟩
    unfold worldMass
    split_ifs <;> linarith
  total := by
    rw [← Fintype.prod_sum]
    apply Finset.prod_eq_one
    intro i _
    fin_cases j <;> simp [worldMass,Fin.sum_univ_succ] <;> ring

/-- An extended observed genealogy. Empty children record extinct lineages;
unary vertices may remain because the set of nontrivial edge cuts ignores
their duplication. -/
inductive BDTree (α : Type*) where
  | empty : BDTree α
  | tip : α → BDTree α
  | fork : BDTree α → BDTree α → BDTree α
  deriving DecidableEq

namespace BDTree

def taxa {α : Type*} [DecidableEq α] : BDTree α → Finset α
  | .empty => ∅
  | .tip a => {a}
  | .fork l r => taxa l ∪ taxa r

def map {α γ : Type*} (f : α → γ) : BDTree α → BDTree γ
  | .empty => .empty
  | .tip a => .tip (f a)
  | .fork l r => .fork (map f l) (map f r)

def ofSpecies {α : Type*} : GeneTree α → BDTree α
  | .leaf a => .tip a
  | .fork l r => .fork (ofSpecies l) (ofSpecies r)

/-- The label sets on the two sides of an actual edge. Overlap edges and
trivial edges are discarded exactly as in FastMulRFS compression. -/
def cut {α : Type*} [DecidableEq α] (inside outside : Finset α) :
    Finset (Finset (Finset α)) :=
  if Disjoint inside outside ∧ 2 ≤ inside.card ∧ 2 ≤ outside.card
  then {{inside, outside}} else ∅

/-- Descend through the genealogy, carrying the labels outside the current
subtree. The incoming edge of a fork is included; at the whole-tree root
its outside is empty, so it contributes nothing. -/
def cuts {α : Type*} [DecidableEq α] :
    BDTree α → Finset α → Finset (Finset (Finset α))
  | .empty, _ => ∅
  | .tip _, _ => ∅
  | .fork l r, outside =>
      cut (taxa l ∪ taxa r) outside ∪
      cuts l (taxa r ∪ outside) ∪ cuts r (taxa l ∪ outside)

end BDTree

/-- A history with at most one lineage at every internal species-branch
endpoint. Hidden within-edge events have already been integrated out; with
zero survivors the entire species subtree vanishes, and with one survivor
there is a single continuation into each daughter species edge. Terminal
genealogies have arbitrary shape and arbitrary copy number. -/
inductive BoundaryHistory {α : Type*} : GeneTree α → Type _
  | extinct (s : GeneTree α) : BoundaryHistory s
  | terminal (a : α) (copies : BDTree Unit) : BoundaryHistory (.leaf a)
  | speciation {l r : GeneTree α} (left : BoundaryHistory l)
      (right : BoundaryHistory r) : BoundaryHistory (.fork l r)

namespace BoundaryHistory

def observed {α : Type*} : {s : GeneTree α} → BoundaryHistory s → BDTree α
  | _, .extinct _ => .empty
  | _, .terminal a copies => copies.map (fun _ => a)
  | _, .speciation l r => .fork l.observed r.observed

def erased {α : Type*} : {s : GeneTree α} → BoundaryHistory s → BDTree α
  | _, .extinct _ => .empty
  | _, .terminal a copies => if copies.taxa.Nonempty then .tip a else .empty
  | _, .speciation l r => .fork l.erased r.erased

def Complete {α : Type*} : {s : GeneTree α} → BoundaryHistory s → Prop
  | _, .extinct _ => False
  | _, .terminal _ copies => copies.taxa.Nonempty
  | _, .speciation l r => l.Complete ∧ r.Complete

end BoundaryHistory

/-- Loss-only pruning with extinct and unary vertices still explicit. -/
inductive BDPrunes {α : Type*} : BDTree α → GeneTree α → Prop
  | extinct (s : GeneTree α) : BDPrunes .empty s
  | tip (a : α) : BDPrunes (.tip a) (.leaf a)
  | fork {x y : BDTree α} {l r : GeneTree α} (left : BDPrunes x l)
      (right : BDPrunes y r) : BDPrunes (.fork x y) (.fork l r)

/-- Nonnegative rates and finite branch durations are checked by the client.
The closed forms below are the classical one-ancestor linear birth-death
transition identities, used as explicit background to the rate certificate. -/
structure BDEdge where
  duplication : ℝ
  loss : ℝ
  duration : ℝ

def BDEdge.Valid (e : BDEdge) : Prop :=
  0 ≤ e.duplication ∧ 0 ≤ e.loss ∧ 0 ≤ e.duration

def bdAux (e : BDEdge) : ℝ :=
  if e.duplication = e.loss then e.duration
  else (Real.exp ((e.duplication-e.loss)*e.duration)-1) / (e.duplication-e.loss)

def bdP0 (e : BDEdge) : ℝ := e.loss * bdAux e / (1+e.duplication*bdAux e)
def bdP1 (e : BDEdge) : ℝ :=
  Real.exp ((e.duplication-e.loss)*e.duration) / (1+e.duplication*bdAux e)^2
def bdNoEvent (e : BDEdge) : ℝ := Real.exp (-(e.duplication+e.loss)*e.duration)
def bdNoLossRatio (e : BDEdge) : ℝ :=
  e.duplication/(e.duplication+e.loss) * (1-bdNoEvent e)
def bdNoLoss (e : BDEdge) (z : ℝ) : ℝ :=
  bdNoEvent e*z / (1-bdNoLossRatio e*z)

/-- Each vertex carries its incoming branch. The root branch is an optional
stem; duration zero gives the model initialized at the root with one copy. -/
inductive BDModel where
  | terminal : BDEdge → BDModel
  | speciation : BDEdge → BDModel → BDModel → BDModel

def BDModel.Valid : BDModel → Prop
  | .terminal e => e.Valid
  | .speciation e l r => e.Valid ∧ l.Valid ∧ r.Valid

structure BDValues where
  capped : ℝ
  noLoss : ℝ
  witness : ℝ
  overlap : ℝ

def bdValues : BDModel → BDValues
  | .terminal e => ⟨1, bdNoLoss e 1, 1-bdP0 e, bdNoLoss e 1⟩
  | .speciation e l r =>
      let a := bdValues l
      let b := bdValues r
      ⟨bdP0 e + bdP1 e*a.capped*b.capped,
       bdNoLoss e (a.noLoss*b.noLoss),
       bdP1 e*a.witness*b.witness,
       bdNoEvent e*a.overlap*b.overlap⟩

def bdAdverseBound (v : BDValues) : ℝ := 1-v.capped-v.noLoss+v.overlap
def bdMargin (v : BDValues) : ℝ := v.witness-bdAdverseBound v

/-- Conditional endpoint-count semantics of a nonterminal branch. `count`
is the ordinary count law; `lossFree` is its no-loss subprobability law.
Each surviving lineage independently succeeds below the branch with the
displayed child probabilities. The cap and witness gates retain only zero
or one survivors, whereas the no-loss event sums over every copy number. -/
def bdEndpointValues (count lossFree : ℕ → ℝ) (children : BDValues) : BDValues :=
  ⟨∑' k, count k * (if k = 0 then 1 else if k = 1 then children.capped else 0),
   ∑' k, lossFree k * children.noLoss^k,
   ∑' k, count k * (if k = 1 then children.witness else 0),
   ∑' k, lossFree k * (if k = 0 then 1 else if k = 1 then children.overlap else 0)⟩

def bdChildren (l r : BDValues) : BDValues :=
  ⟨l.capped*r.capped, l.noLoss*r.noLoss,
   l.witness*r.witness, l.overlap*r.overlap⟩

def bdBranchValues (e : BDEdge) (c : BDValues) : BDValues :=
  ⟨bdP0 e+bdP1 e*c.capped, bdNoLoss e c.noLoss,
   bdP1 e*c.witness, bdNoEvent e*c.overlap⟩

noncomputable def eventMass {Ω : Type*} [Fintype Ω]
    (μ : FamilyLaw Ω) (P : Ω → Prop) : ℝ :=
  ∑ x, μ.mass x * indicator (P x)

/-- Independently discard families failing an ascertainment rule. This is
the normalized accepted-family law, not a change to the gene process. -/
noncomputable def conditionedLaw {Ω : Type*} [Fintype Ω]
    (μ : FamilyLaw Ω) (accept : Ω → Prop) (ha : 0 < eventMass μ accept) :
    FamilyLaw Ω := by
  classical
  refine {
    mass := fun x => if accept x then μ.mass x/eventMass μ accept else 0
    nonneg := ?_
    total := ?_ }
  · intro x
    split_ifs
    · exact div_nonneg (μ.nonneg x) ha.le
    · exact le_rfl
  · have hx : ∀ x, (if accept x then μ.mass x/eventMass μ accept else 0) =
        (μ.mass x*indicator (accept x))/eventMass μ accept := by
      intro x
      by_cases h : accept x <;> simp [indicator, h]
    simp_rw [hx]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt ha)

end

end FastMulRFS
