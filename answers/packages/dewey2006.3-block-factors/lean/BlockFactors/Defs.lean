import Mathlib

noncomputable section

set_option autoImplicit false

namespace BlockFactors

open scoped BigOperators

abbrev Row := ℕ
abbrev Residue := Row × ℕ
abbrev Column := Finset Residue
abbrev Alignment := List Column
abbrev Edge := Row × Row
abbrev EdgeSet := Finset Edge
abbrev Vec (d : ℕ) := Fin d → ℝ

def project (rows : Finset Row) (alignment : Alignment) : Alignment :=
  (alignment.map (fun c => c.filter (fun r => r.1 ∈ rows))).filter (fun c => c ≠ ∅)

def rowTrack (row : Row) (alignment : Alignment) : List ℕ :=
  alignment.flatMap (fun c => (c.filter (fun r => r.1 = row)).toList.map Prod.snd)

def WellFormed (rows : Finset Row) (length : Row → ℕ) (A : Alignment) : Prop :=
  (∀ c ∈ A, c.Nonempty ∧ (∀ r ∈ c, r.1 ∈ rows) ∧
    (∀ r ∈ c, ∀ s ∈ c, r.1 = s.1 → r = s)) ∧
  ∀ row ∈ rows, rowTrack row A = List.range (length row)

def edgeRows (e : Edge) : Finset Row := {e.1, e.2}

def graphRows (edges : EdgeSet) : Finset Row := edges.biUnion edgeRows

def canonicalEdge (u v : Row) : Edge := (min u v, max u v)

def cycleEdges (cycle : List Row) : EdgeSet :=
  ((cycle.zip (cycle.drop 1 ++ cycle.take 1)).map
    (fun uv => canonicalEdge uv.1 uv.2)).toFinset

def SimpleCycle (E : EdgeSet) (cycle : List Row) : Prop :=
  3 ≤ cycle.length ∧ cycle.Nodup ∧ cycleEdges cycle ⊆ E

def GroupPartition {k : ℕ} (E : EdgeSet) (group : Fin k → EdgeSet) : Prop :=
  (Finset.univ.biUnion group = E) ∧ ∀ i j, i ≠ j → Disjoint (group i) (group j)

def Unsplit {k : ℕ} (E : EdgeSet) (group : Fin k → EdgeSet) : Prop :=
  ∀ cycle : List Row, SimpleCycle E cycle → ∃ i, cycleEdges cycle ⊆ group i

def summary {d : ℕ} (feature : Edge → Alignment → Vec d) (E : EdgeSet)
    (A : Alignment) : Vec d :=
  fun j => ∑ e ∈ E, feature e (project (edgeRows e) A) j

def summaries {d : ℕ} (length : Row → ℕ) (feature : Edge → Alignment → Vec d)
    (E : EdgeSet) : Set (Vec d) :=
  {x | ∃ A, WellFormed (graphRows E) length A ∧ summary feature E A = x}

def minkowski {d k : ℕ} (factor : Fin k → Set (Vec d)) : Set (Vec d) :=
  {x | ∃ points : Fin k → Vec d, (∀ i, points i ∈ factor i) ∧
    x = (fun j => ∑ i, points i j)}

def dot {d : ℕ} (w x : Vec d) : ℝ := ∑ j, w j * x j

def exposed {d : ℕ} (P : Set (Vec d)) (w : Vec d) : Set (Vec d) :=
  {x | x ∈ P ∧ ∀ y ∈ P, dot w y ≤ dot w x}

def matchingRows (A : Alignment) (u v : Row) : List (Option ℕ × Option ℕ) :=
  (project {u, v} A).map (fun c =>
    (((c.filter (fun r => r.1 = u)).toList.head?).map Prod.snd,
     ((c.filter (fun r => r.1 = v)).toList.head?).map Prod.snd))

def affineValue (seq : Row → List Bool) (u v : Row) (A : Alignment) : ℤ :=
  ((matchingRows A u v).foldl (fun (acc : ℤ × Option Row) col =>
    let (value, last) := acc
    match col with
    | (some i, some j) =>
        (value + if (seq u)[i]? = (seq v)[j]? then 2 else -1, none)
    | (some _, none) => (value - 2 - (if last = some u then 0 else 1), some u)
    | (none, some _) => (value - 2 - (if last = some v then 0 else 1), some v)
    | (none, none) => acc) (0, none)).1

def affineSummary (seq : Row → List Bool) (weight : Edge → ℝ)
    (E : EdgeSet) (A : Alignment) : ℝ :=
  ∑ e ∈ E, weight e * (affineValue seq e.1 e.2 A : ℝ)

end BlockFactors
