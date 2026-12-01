import Mathlib

/-!
Concrete unit-fragment alignment model for the DIALIGN anchor reduction.
Source-reviewed draft; this project has deliberately not been compiled.
The graph, residues, actual sequence lists, and acceptance scans are all defined here.
There are no custom axioms.  `noncomputable` supplies classical decisions and finite enumeration.
-/

namespace GreedyAnchors

universe u

structure Graph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  loopless : ∀ a, ¬ adj a a

variable {V : Type u}

abbrev Incidence (G : Graph V) := {p : V × V // G.adj p.1 p.2}

/-- Every constructor is a distinct residue, even when all residue letters are A. -/
inductive Site (G : Graph V) where
  | left (v : V)
  | right (v : V)
  | first (e : Incidence G)
  | second (e : Incidence G)

/-- Distinct sequence identifiers; a singleton for each representative and a pair per incidence. -/
inductive SeqId (G : Graph V) where
  | left (v : V)
  | right (v : V)
  | edge (e : Incidence G)

def owner {G : Graph V} : Site G → SeqId G
  | .left v => .left v
  | .right v => .right v
  | .first e => .edge e
  | .second e => .edge e

def sequence {G : Graph V} : SeqId G → List (Site G)
  | .left v => [.left v]
  | .right v => [.right v]
  | .edge e => [.first e, .second e]

/-- A column assignment is strictly increasing along every literal input sequence. -/
def OrderCorrect {G : Graph V} (c : Site G → ℕ) : Prop :=
  ∀ s : SeqId G, (sequence s).Pairwise (fun a b => c a < c b)

abbrev Fragment (G : Graph V) := Site G × Site G

def anchorLeft {G : Graph V} (e : Incidence G) : Fragment G :=
  (.left e.val.1, .first e)

def anchorRight {G : Graph V} (e : Incidence G) : Fragment G :=
  (.right e.val.2, .second e)

def vertexFragment {G : Graph V} (v : V) : Fragment G := (.left v, .right v)

def Anchors (G : Graph V) : Set (Fragment G) :=
  {f | ∃ e, f = anchorLeft e ∨ f = anchorRight e}

/-- The mandatory prefix anchors together with the vertex candidates indexed by S. -/
def closed {G : Graph V} (S : Set V) : Set (Fragment G) :=
  {f | f ∈ Anchors G ∨ ∃ v, v ∈ S ∧ f = vertexFragment v}

def Satisfies {G : Graph V} (c : Site G → ℕ) (f : Fragment G) : Prop :=
  c f.1 = c f.2

/-- Ordinary extendability to one multiple alignment, not an abstract conflict predicate. -/
def Feasible {G : Graph V} (F : Set (Fragment G)) : Prop :=
  ∃ c : Site G → ℕ, OrderCorrect c ∧ ∀ f, f ∈ F → Satisfies c f

/-- General literal-sequence feasibility, used to state the sharp length-one boundary. -/
def FamilyFeasible {α : Type*} (sequences : List (List α)) (F : Set (α × α)) : Prop :=
  ∃ c : α → ℕ,
    (∀ s, s ∈ sequences → s.Pairwise (fun a b => c a < c b)) ∧
    ∀ f, f ∈ F → c f.1 = c f.2

def Independent (G : Graph V) (S : Set V) : Prop :=
  ∀ a, a ∈ S → ∀ b, b ∈ S → ¬ G.adj a b

noncomputable def threeColumns {G : Graph V} (S : Set V) : Site G → ℕ := by
  classical
  exact fun p => match p with
    | .left v => if v ∈ S then 1 else 0
    | .right v => if v ∈ S then 1 else 2
    | .first e => if e.val.1 ∈ S then 1 else 0
    | .second e => if e.val.2 ∈ S then 1 else 2

def listSet {α : Type*} (xs : List α) : Set α := {a | a ∈ xs}

/-- Literal greedy unit-fragment assembly. -/
noncomputable def fragmentStep {G : Graph V} (F : Set (Fragment G))
    (f : Fragment G) : Set (Fragment G) := by
  classical
  exact if Feasible (insert f F) then insert f F else F

noncomputable def fragmentScan {G : Graph V} :
    List (Fragment G) → Set (Fragment G) → Set (Fragment G)
  | [], F => F
  | f :: fs, F => fragmentScan fs (fragmentStep F f)

/-- The usual ordered greedy independent-set step. -/
noncomputable def independentStep (G : Graph V) (S : Set V) (v : V) : Set V := by
  classical
  exact if ∀ a, a ∈ S → ¬ G.adj a v then insert v S else S

noncomputable def independentScan (G : Graph V) : List V → Set V → Set V
  | [], S => S
  | v :: vs, S => independentScan G vs (independentStep G S v)

/-- A finite, explicitly enumerated prefix, with both copying anchors per incidence. -/
def anchorsOf {G : Graph V} : List (Incidence G) → List (Fragment G)
  | [] => []
  | e :: es => anchorLeft e :: anchorRight e :: anchorsOf es

noncomputable def incidenceList (G : Graph V) [Fintype V] : List (Incidence G) := by
  classical
  exact (Finset.univ : Finset (Incidence G)).toList

noncomputable def anchorPrefix (G : Graph V) [Fintype V] : List (Fragment G) :=
  anchorsOf (incidenceList G)

def canonicalOrder (n : ℕ) : List (Fin n) := List.finRange n

/-- The entire reduction input, including its compulsory anchors, starts from empty. -/
noncomputable def reductionInput {n : ℕ} (G : Graph (Fin n)) : List (Fragment G) :=
  anchorPrefix G ++ (canonicalOrder n).map vertexFragment

noncomputable def reductionSequences {n : ℕ} (G : Graph (Fin n)) :
    List (List (Site G)) :=
  (canonicalOrder n).map (fun v => sequence (SeqId.left v)) ++
  (canonicalOrder n).map (fun v => sequence (SeqId.right v)) ++
  (incidenceList G).map (fun e => sequence (SeqId.edge e))

end GreedyAnchors
