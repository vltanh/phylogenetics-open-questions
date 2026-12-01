module
public import Mathlib

@[expose] public section
namespace OrderConflicts

/-- The finite input is the first n rows and m columns of this function; all other entries
are ignored. Real values, including equal values, are permitted. -/
abbrev Data := ℕ → ℕ → ℝ
abbrev Edge := ℕ × ℕ

def increasing (a : Data) (rows : Finset ℕ) (cols : List ℕ) : Prop :=
  ∀ i ∈ rows, cols.Pairwise (fun x y => a i x < a i y)

def OPSM (a : Data) (n m k s : ℕ) : Prop :=
  ∃ (rows : Finset ℕ) (cols : List ℕ), rows ⊆ Finset.range n ∧ rows.card = k ∧
    cols.Nodup ∧ cols.toFinset ⊆ Finset.range m ∧ cols.length = s ∧ increasing a rows cols

def Reference (a : Data) (anchor m : ℕ) (order : List ℕ) : Prop :=
  order.Perm (List.range m) ∧ order.Pairwise (fun x y => a anchor x ≤ a anchor y)

/-- A scan returns an adjacent non-increase (including equality), if one exists. -/
noncomputable def badPair (a : Data) (i : ℕ) : List ℕ → Option Edge
  | [] => none
  | [_] => none
  | x :: y :: rest => if a i x < a i y then badPair a i (y :: rest) else some (x,y)

noncomputable def bad (a : Data) (cols : List ℕ) : List ℕ → Option (ℕ × Edge)
  | [] => none
  | i :: rest =>
      match badPair a i cols with
      | some pair => some (i,pair)
      | none => bad a cols rest

/-- All allowed children may be visited. The second coordinate counts calls in this full
search tree, bounding the early-exit depth-first implementation. -/
noncomputable def search (a : Data) (anchor k s : ℕ) :
    ℕ → List ℕ → List ℕ → Bool × ℕ
  | 0, rows, cols => ((bad a cols rows).isNone, 1)
  | fuel+1, rows, cols =>
    match bad a cols rows with
    | none => (true, 1)
    | some (i,x,y) =>
      let row := if i ≠ anchor ∧ k < rows.length then
        search a anchor k s fuel (rows.erase i) cols else (false, 0)
      let left := if s < cols.length then search a anchor k s fuel rows (cols.erase x)
        else (false, 0)
      let right := if s < cols.length then search a anchor k s fuel rows (cols.erase y)
        else (false, 0)
      (row.1 || left.1 || right.1, 1 + row.2 + left.2 + right.2)

def graphOn (v : ℕ) (edges : List Edge) : Prop :=
  edges.Nodup ∧ ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < v

def Clique (v : ℕ) (edges : List Edge) (t : ℕ) : Prop :=
  ∃ c : Finset ℕ, c ⊆ Finset.range v ∧ c.card = t ∧
    ∀ x ∈ c, ∀ y ∈ c, x < y → (x,y) ∈ edges

def incident (v : ℕ) (e : Edge) : Bool := decide (v = e.1 ∨ v = e.2)

/-- Within a pair the bits 0 and 1 are either kept or interchanged. -/
def rankValue (swapped : Bool) (j : ℕ) : ℝ :=
  (2 * (j / 2) + (if swapped then 1 - j % 2 else j % 2) : ℕ)

/-- t+1 ordinary rows, followed by one vertex row. The column pairs index edges. -/
def rowConstruction (t : ℕ) (edges : List Edge) : Data := fun i j =>
  rankValue (if i ≤ t then false else
    (edges[j / 2]?).any (incident (i - (t+1)))) j

/-- |E|+1 ordinary rows, followed by one row per edge. Column pairs index vertices. -/
def colConstruction (edges : List Edge) : Data := fun i j =>
  rankValue (if i ≤ edges.length then false else
    (edges[i - (edges.length+1)]?).any (incident (j / 2))) j


/-- Pairs in increasing column-index order that fail to have a unanimous strict sign. -/
def Disputed (a : Data) (n : ℕ) (x y : ℕ) : Prop :=
  ¬ (∀ i < n, a i x < a i y) ∧ ¬ (∀ i < n, a i y < a i x)

def DisjointDisputes (a : Data) (n m : ℕ) (pairs : Finset Edge) : Prop :=
  (∀ x y, (x,y) ∈ pairs ↔ x < y ∧ y < m ∧ Disputed a n x y) ∧
    ∀ e ∈ pairs, ∀ f ∈ pairs, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def SupportsPair (a : Data) (i : ℕ) (order : List ℕ) (e : Edge) : Prop :=
  if order.idxOf e.1 < order.idxOf e.2 then a i e.1 < a i e.2 else a i e.2 < a i e.1

/-- Exact cover condition on the bipartite incompatibility graph for one reference order. -/
def Covers (a : Data) (n : ℕ) (pairs : Finset Edge) (order : List ℕ)
    (rowCover : Finset ℕ) (pairCover : Finset Edge) : Prop :=
  ∀ i < n, ∀ e ∈ pairs, ¬ SupportsPair a i order e → i ∈ rowCover ∨ e ∈ pairCover

noncomputable def closeRows (a : Data) (n : ℕ) (o : List ℕ) (cr rs : Finset ℕ) (ps : Finset Edge) :
    Finset ℕ := by
  classical
  exact rs ∪ ((Finset.range n \ cr).filter fun i => ∀ e ∈ ps, SupportsPair a i o e)

noncomputable def closePairs (a : Data) (pairs cp : Finset Edge) (o : List ℕ)
    (rs : Finset ℕ) (ps : Finset Edge) : Finset Edge := by
  classical
  exact ps ∪ ((pairs \ cp).filter fun e => ∀ i ∈ rs, SupportsPair a i o e)

end OrderConflicts

namespace OrderConflictsChallenge
open OrderConflicts

theorem budget_decision (a : Data) (n m k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (hkn : k ≤ n) (hsm : s ≤ m) (orders : ℕ → List ℕ)
    (horders : ∀ i < n, Reference a i m (orders i)) :
    OPSM a n m k s ↔ ∃ i < n - k + 1,
      (search a i k s (n - k + (m - s)) (List.range n) (orders i)).1 = true := by
  sorry

theorem search_nodes (a : Data) (anchor k s fuel : ℕ) (rows cols : List ℕ) :
    (search a anchor k s fuel rows cols).2 < 3^(fuel+1) := by
  sorry

theorem row_clique (v t : ℕ) (edges : List Edge) (hg : graphOn v edges)
    (ht : 2 ≤ t) (hv : t ≤ v) (he : t.choose 2 ≤ edges.length) :
    Clique v edges t ↔
      OPSM (rowConstruction t edges) (t+1+v) (2*edges.length) (v+1)
        (edges.length + t.choose 2) := by
  sorry

theorem column_clique (v t : ℕ) (edges : List Edge) (hg : graphOn v edges)
    (ht : 2 ≤ t) (hv : t ≤ v) (he : t.choose 2 ≤ edges.length) :
    Clique v edges t ↔
      OPSM (colConstruction edges) (2*edges.length+1) (2*v)
        (edges.length+1+t.choose 2) (2*v-t) := by
  sorry

theorem cover_decision (a : Data) (n m k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (hkn : k ≤ n) (hsm : s ≤ m) (pairs : Finset Edge) (hp : DisjointDisputes a n m pairs)
    (orders : ℕ → List ℕ) (ho : ∀ i < n, Reference a i m (orders i))
    (cr : ℕ → Finset ℕ) (cp : ℕ → Finset Edge)
    (hc : ∀ i < n, cr i ⊆ Finset.range n ∧ cp i ⊆ pairs ∧
      Covers a n pairs (orders i) (cr i) (cp i)) :
    OPSM a n m k s ↔ ∃ i < n-k+1, ∃ rs ⊆ cr i, ∃ ps ⊆ cp i,
      (∀ j ∈ rs, ∀ e ∈ ps, SupportsPair a j (orders i) e) ∧
      let rows := closeRows a n (orders i) (cr i) rs ps
      let fullPairs := closePairs a pairs (cp i) (orders i) rs ps
      i ∈ rows ∧ k ≤ rows.card ∧ s ≤ m - pairs.card + fullPairs.card := by
  sorry

end OrderConflictsChallenge
