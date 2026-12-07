module
public import Mathlib
@[expose] public noncomputable section

open scoped BigOperators

namespace MultifurcatingDTL

variable {G B Taxon : Type} [DecidableEq G] [DecidableEq B] [DecidableEq Taxon]

abbrev Score := ℕ∞

structure Model (G B Taxon : Type) [DecidableEq G] [DecidableEq B] where
  geneRoot : G
  geneRank : G → ℕ
  children : G → Finset G
  hard : G → Bool
  geneTaxon : G → Option Taxon
  stem : B
  slice : B → ℕ
  daughters : B → List B
  speciesTaxon : B → Option Taxon
  duplication : ℕ
  transfer : ℕ
  loss : ℕ

/-- The supplied ranked gene tree and the subdivided dated species tree. -/
structure WellFormed (m : Model G B Taxon) : Prop where
  gene_parent : ∀ u, u ≠ m.geneRoot → ∃! v, u ∈ m.children v
  gene_root : ∀ u, m.geneRoot ∉ m.children u
  gene_rank : ∀ {u v}, v ∈ m.children u → m.geneRank v < m.geneRank u
  gene_degree : ∀ u, (m.children u).card ≠ 1
  gene_leaf : ∀ u, (m.geneTaxon u).isSome ↔ m.children u = ∅
  species_parent : ∀ x, x ≠ m.stem → ∃! y, x ∈ m.daughters y
  species_root : ∀ x, m.stem ∉ m.daughters x
  species_dates : ∀ {x y}, y ∈ m.daughters x → m.slice y + 1 = m.slice x
  daughter_nodup : ∀ x, (m.daughters x).Nodup
  species_leaf : ∀ x, (m.speciesTaxon x).isSome ↔ m.daughters x = []
  present : ∀ x, m.daughters x = [] ↔ m.slice x = 0
  species_labels : ∀ {x y t}, m.speciesTaxon x = some t → m.speciesTaxon y = some t → x = y
  mapped : ∀ {u t}, m.geneTaxon u = some t → ∃ x, m.speciesTaxon x = some t

structure Cell (G B : Type) where
  owner : G
  group : Finset G
  branch : B
  deriving DecidableEq

structure Step (G B : Type) where
  price : ℕ
  next : List (Cell G B)

def fixedVertex (m : Model G B Taxon) (u : G) : Prop :=
  m.hard u = true ∧ 2 < (m.children u).card

def validCell (m : Model G B Taxon) (c : Cell G B) : Prop :=
  (m.children c.owner = ∅ ∧ c.group = ∅) ∨
  (c.group.Nonempty ∧ c.group ⊆ m.children c.owner ∧
    (fixedVertex m c.owner → c.group.card = 1 ∨ c.group = m.children c.owner))

def projectedGroup (daughters : Finset B) (allocation : B → Finset G) : Finset G :=
  daughters.biUnion allocation

def partitionsInto (daughters : Finset B) (allocation : B → Finset G) (group : Finset G) : Prop :=
  projectedGroup daughters allocation = group ∧
  ∀ ⦃x⦄, x ∈ daughters → ∀ ⦃y⦄, y ∈ daughters → x ≠ y →
    Disjoint (allocation x) (allocation y)

def occupied (daughters : List B) (allocation : B → Finset G) : List B :=
  daughters.filter fun x => decide (allocation x ≠ ∅)

def boundaryStep (m : Model G B Taxon) (c : Cell G B) (f : B → Finset G) : Step G B :=
  let active := occupied (m.daughters c.branch) f
  ⟨((m.daughters c.branch).length - active.length) * m.loss,
    active.map fun x => ⟨c.owner, f x, x⟩⟩

def contemporary (m : Model G B Taxon) (donor receiver : B) : Prop :=
  m.slice donor = m.slice receiver ∧ donor ≠ receiver

inductive Exit (m : Model G B Taxon) : Cell G B → Step G B → Prop
  | terminal {u x t}
      (gene : m.geneTaxon u = some t) (species : m.speciesTaxon x = some t) :
      Exit m ⟨u, ∅, x⟩ ⟨0, []⟩
  | alias {u i x} (child : i ∈ m.children u) :
      Exit m ⟨u, {i}, x⟩ ⟨0, [⟨i, m.children i, x⟩]⟩
  | pass {u a x y} (only : m.daughters x = [y]) :
      Exit m ⟨u, a, x⟩ ⟨0, [⟨u, a, y⟩]⟩
  | leafLoss {u x y} (leaf : m.children u = ∅)
      (real : 2 ≤ (m.daughters x).length) (dy : y ∈ m.daughters x) :
      Exit m ⟨u, ∅, x⟩ ⟨((m.daughters x).length - 1) * m.loss, [⟨u, ∅, y⟩]⟩
  | divergence {u a x} (f : B → Finset G)
      (real : 2 ≤ (m.daughters x).length) (nonempty : a.Nonempty)
      (part : partitionsInto (m.daughters x).toFinset f a)
      (hard : fixedVertex m u → (occupied (m.daughters x) f).length = 1 ∨
        ∀ y ∈ occupied (m.daughters x) f, (f y).card = 1) :
      Exit m ⟨u, a, x⟩ (boundaryStep m ⟨u, a, x⟩ f)
  | duplication {u a c d x}
      (soft : ¬fixedVertex m u) (cne : c.Nonempty) (dne : d.Nonempty)
      (disjoint : Disjoint c d) (union : c ∪ d = a) :
      Exit m ⟨u, a, x⟩ ⟨m.duplication, [⟨u, c, x⟩, ⟨u, d, x⟩]⟩
  | transfer {u a c d x y}
      (soft : ¬fixedVertex m u) (cne : c.Nonempty) (dne : d.Nonempty)
      (disjoint : Disjoint c d) (union : c ∪ d = a) (time : contemporary m x y) :
      Exit m ⟨u, a, x⟩ ⟨m.transfer, [⟨u, c, x⟩, ⟨u, d, y⟩]⟩

/-- Finite reduced histories, allowing repeated same-slice TL steps. -/
inductive History (m : Model G B Taxon) : Cell G B → ℕ → Prop
  | exit {c step} (rule : Exit m c step) (prices : Fin step.next.length → ℕ)
      (rest : ∀ i, History m (step.next.get i) (prices i)) :
      History m c (step.price + ∑ i, prices i)
  | move {u a x y p} (time : contemporary m x y) (rest : History m ⟨u, a, y⟩ p) :
      History m ⟨u, a, x⟩ (m.transfer + m.loss + p)

def cheapest (f : ℕ → Prop) : Score :=
  sInf {s | ∃ p : ℕ, f p ∧ s = (p : Score)}

def ordinaryValue (m : Model G B Taxon) (cost : Cell G B → Score) (c : Cell G B) : Score :=
  sInf {s | ∃ step, Exit m c step ∧ s = (step.price : Score) + (step.next.map cost).sum}

def transferValue (m : Model G B Taxon) (exitValue : Cell G B → Score) (c : Cell G B) : Score :=
  min (exitValue c) (((m.transfer + m.loss : ℕ) : Score) +
    sInf {s | ∃ y, contemporary m c.branch y ∧ s = exitValue {c with branch := y}})

def satisfies (m : Model G B Taxon) (table : Cell G B → Score) : Prop :=
  ∀ c, validCell m c → table c = transferValue m (ordinaryValue m table) c

def daughterWeights (profile : B → Finset G → Score) (loss : ℕ) (y : B) (group : Finset G) :
    Score :=
  if group = ∅ then (loss : Score) else profile y group

def daughterPrefix (profile : B → Finset G → Score) (loss : ℕ) :
    List B → Finset G → Score
  | [], group => if group = ∅ then 0 else ⊤
  | y :: rest, group => group.powerset.inf fun d =>
      daughterWeights profile loss y d + daughterPrefix profile loss rest (group \ d)

def assignmentValue (profile : B → Finset G → Score) (loss : ℕ)
    (daughters : List B) (group : Finset G) : Score :=
  sInf {s | ∃ f : B → Finset G, partitionsInto daughters.toFinset f group ∧
    s = (daughters.map fun y => daughterWeights profile loss y (f y)).sum}

def hardAssignmentValue (profile : B → Finset G → Score) (loss : ℕ)
    (daughters : List B) (group : Finset G) : Score :=
  sInf {s | ∃ f : B → Finset G, partitionsInto daughters.toFinset f group ∧
    (∀ y ∈ occupied daughters f, (f y).card = 1) ∧
    s = (daughters.map fun y => daughterWeights profile loss y (f y)).sum}

def matchingValue (profile : B → Finset G → Score) (loss : ℕ)
    (daughters : List B) (group : Finset G) : Score :=
  sInf {s | ∃ f : G → B, Set.InjOn f (↑group : Set G) ∧
    (∀ i ∈ group, f i ∈ daughters) ∧
    s = (((daughters.length - group.card) * loss : ℕ) : Score) + ∑ i ∈ group, profile (f i) {i}}

def movePathCost (sameLayer : B → B → Prop) (stepPrice : ℕ) (exitValue : B → Score) (x : B) :
    Score :=
  sInf {s | ∃ path : List B, (x :: path).IsChain sameLayer ∧
    s = ((path.length * stepPrice : ℕ) : Score) + exitValue ((x :: path).getLast (by simp))}

end MultifurcatingDTL
