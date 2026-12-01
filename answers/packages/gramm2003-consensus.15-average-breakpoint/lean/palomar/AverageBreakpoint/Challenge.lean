module
public import Mathlib
public section

namespace AverageBreakpoint

abbrev Edge := Finset ℕ
abbrev Edges := Finset Edge
abbrev Profile := List Edges

def vertices (n : ℕ) := Finset.range (2 * (n + 1))
def pair (a b : ℕ) : Edge := {a,b}
def geneEdges (n : ℕ) : Edges :=
  (Finset.range (n + 1)).image (fun i => pair (2*i) (2*i+1))

def perfect (n : ℕ) (M : Edges) : Prop :=
  (∀ e ∈ M, e.card = 2 ∧ e ⊆ vertices n) ∧
  ∀ a ∈ vertices n, ∃! e, e ∈ M ∧ a ∈ e

def reach (A : Edges) (a b : ℕ) : Prop :=
  Relation.ReflTransGen (fun i j => ∃ e ∈ A, i ∈ e ∧ j ∈ e) a b

def tour (n : ℕ) (M : Edges) : Prop :=
  perfect n M ∧ ∀ a ∈ vertices n, reach (geneEdges n ∪ M) 0 a

def valid (n : ℕ) (P : Profile) : Prop := P ≠ [] ∧ ∀ M ∈ P, tour n M

def dist (X Y : Edges) := (X \ Y).card
def cost (P : Profile) (M : Edges) := (P.map (fun I => dist I M)).sum
def weight (P : Profile) (e : Edge) := (P.filter (fun I => decide (e ∈ I))).length
def score (P : Profile) (M : Edges) := ∑ e ∈ M, weight P e
def optimal (n : ℕ) (P : Profile) (M : Edges) : Prop :=
  tour n M ∧ ∀ V, tour n V → cost P M ≤ cost P V
def observed (P : Profile) : Edges := P.foldl (· ∪ ·) ∅

def heavy (P : Profile) :=
  (observed P).filter (fun e => 5 * P.length < 6 * weight P e)
def medium (P : Profile) :=
  (observed P).filter (fun e => P.length < 2 * weight P e ∧ 6 * weight P e ≤ 5 * P.length)
def radius (d k : ℕ) := (d + k - 1) / k

noncomputable def component (n : ℕ) (fixed : Edges) (v : ℕ) : Edge := by
  classical
  exact (vertices n).filter (fun u => reach (geneEdges n ∪ fixed) v u)

noncomputable def components (n : ℕ) (fixed : Edges) : Finset Edge :=
  (vertices n).image (component n fixed)

def freeEnds (fixed : Edges) (C : Edge) : Edge :=
  C.filter (fun u => (fixed.filter (fun e => u ∈ e)).card = 0)

/-- For a closed component both endpoints of the opening must form a heavy edge.
For an open component use its two free endpoints. -/
def options (P : Profile) (fixed : Edges) (C : Edge) : Finset (ℕ × ℕ) :=
  let ends := freeEnds fixed C
  (C ×ˢ C).filter (fun o => o.1 ≠ o.2 ∧
    (if ends = ∅ then pair o.1 o.2 ∈ heavy P else o.1 ∈ ends ∧ o.2 ∈ ends))

def penalty (P : Profile) (fixed : Edges) (o : ℕ × ℕ) : ℤ :=
  if pair o.1 o.2 ∈ fixed then (weight P (pair o.1 o.2) : ℤ) else 0

def best (S : Finset ℤ) : Option ℤ :=
  if h : S.Nonempty then some (S.max' h) else none

def singletonValue (value : Option ℤ) : Finset ℤ :=
  match value with
  | some x => {x}
  | none => ∅

/-- Backward subset recurrence. The Python implementation caches the forward form.
The fuel equals the number of remaining components at each nontrivial call. -/
def finish (P : Profile) (fixed : Edges) (first : ℕ) :
    ℕ → Finset Edge → ℕ → Option ℤ
  | 0, S, last => if S = ∅ then some (weight P (pair last first) : ℤ) else none
  | fuel+1, S, last => best (S.biUnion (fun C =>
      (options P fixed C).biUnion (fun o =>
        (singletonValue (finish P fixed first fuel (S.erase C) o.2)).image
          (fun v => v + (weight P (pair last o.1) : ℤ) - penalty P fixed o))))

noncomputable def branch (n d : ℕ) (P : Profile) (F : Edges) : Option ℤ := by
  classical
  let fixed := heavy P ∪ F
  if tour n fixed then exact some (score P fixed : ℤ)
  else
    let groups := components n fixed
    let first := component n fixed 0
    let rest := groups.erase first
    if groups.card > 2 * radius d P.length then exact none
    else exact best ((options P fixed first).biUnion (fun o =>
      (singletonValue (finish P fixed o.1 rest.card rest o.2)).image
        (fun v => (score P fixed : ℤ) - penalty P fixed o + v)))

noncomputable def bestScore (n d : ℕ) (P : Profile) : Option ℤ :=
  if (medium P).card > 8 * radius d P.length then none
  else best ((medium P).powerset.biUnion (fun F => singletonValue (branch n d P F)))

def accepts (n d : ℕ) (P : Profile) : Prop :=
  ∃ z, bestScore n d P = some z ∧ ((P.length * (n+1) : ℕ) : ℤ) ≤ z + (d : ℤ)

/-- Index slots in the memoized search. Each branch uses at most three port
indices (initial choice, current exit, next choice) per subset. This is a
combinatorial bound on the Python algorithm, not a Lean evaluation cost. -/
noncomputable def tableSlots (n d : ℕ) (P : Profile) : ℕ := by
  classical
  let B := medium P
  let r := radius d P.length
  if B.card > 8 * r then exact 0
  else exact ∑ F ∈ B.powerset,
    let p := (components n (heavy P ∪ F)).card
    if p ≤ 2*r then 2^p * (2*(n+1))^3 else 0

def pairSum (P : Profile) := (P.map (fun M => cost P M)).sum

end AverageBreakpoint

namespace AverageBreakpointChallenge
open AverageBreakpoint

theorem frequencyBounds (n d : ℕ) (P : Profile) (M : Edges)
    (hv : valid n P) (ht : tour n M) (hd : cost P M ≤ d) :
    (medium P).card * P.length ≤ 8*d ∧
    (M \ (heavy P ∪ medium P)).card * P.length ≤ 2*d := by
  sorry

theorem heavyExchange (n : ℕ) (P : Profile) (M : Edges) (a b : ℕ)
    (hv : valid n P) (opt : optimal n P M)
    (hh : pair a b ∈ heavy P) (absent : pair a b ∉ M) :
    reach (geneEdges n ∪ (M ∩ (heavy P ∪ medium P))) a b := by
  sorry

theorem openedOnce (n : ℕ) (P : Profile) (M : Edges) (C : Edge)
    (hv : valid n P) (opt : optimal n P M)
    (hc : C ∈ components n (heavy P ∪ (M ∩ medium P))) :
    let fixed := heavy P ∪ (M ∩ medium P)
    ((heavy P \ M).filter (fun e => e ⊆ C)).card =
      if freeEnds fixed C = ∅ ∧ C ≠ vertices n then 1 else 0 := by
  sorry

theorem solverCorrect (n d : ℕ) (P : Profile) (hn : 0 < n) (hv : valid n P) :
    accepts n d P ↔ ∃ M, tour n M ∧ cost P M ≤ d := by
  sorry

theorem optimalScore (n d : ℕ) (P : Profile) (M : Edges)
    (hn : 0 < n) (hv : valid n P) (opt : optimal n P M) (hd : cost P M ≤ d) :
    bestScore n d P = some (score P M : ℤ) := by
  sorry

theorem witnessAtScore (n d : ℕ) (P : Profile) (hn : 0 < n) (hv : valid n P)
    (yes : accepts n d P) :
    ∃ M, optimal n P M ∧ cost P M ≤ d ∧ bestScore n d P = some (score P M : ℤ) := by
  sorry

theorem tableBound (n d : ℕ) (P : Profile) :
    tableSlots n d P ≤ 2^(10 * radius d P.length) * (2*(n+1))^3 := by
  sorry

theorem dispersionBounds (n : ℕ) (P : Profile) (M : Edges)
    (hv : valid n P) (opt : optimal n P M) :
    P.length * cost P M ≤ pairSum P ∧ pairSum P ≤ 2 * P.length * cost P M := by
  sorry

end AverageBreakpointChallenge
