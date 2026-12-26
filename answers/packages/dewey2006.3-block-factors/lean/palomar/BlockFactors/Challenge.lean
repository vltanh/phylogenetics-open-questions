import Mathlib

noncomputable section

set_option autoImplicit false

namespace BlockFactorsChallenge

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


open scoped BigOperators

/-- Agreement of ordered projections is sufficient and necessary for gluing two scopes. -/
theorem glueScopes (U W : Finset Row) (length : Row → ℕ) (A B : Alignment)
    (hA : WellFormed U length A) (hB : WellFormed W length B) :
    (∃ C, WellFormed (U ∪ W) length C ∧ project U C = A ∧ project W C = B) ↔
      project (U ∩ W) A = project (U ∩ W) B := by
  sorry

/-- Conditioned bag summaries add through a common ordered separator trace. -/
theorem combineConditional {d : ℕ} (U W : Finset Row) (length : Row → ℕ)
    (left right : Alignment → Vec d) (trace : Alignment) (x : Vec d) :
    (∃ C, WellFormed (U ∪ W) length C ∧ project (U ∩ W) C = trace ∧
      x = left (project U C) + right (project W C)) ↔
    (∃ A B, WellFormed U length A ∧ WellFormed W length B ∧
      project (U ∩ W) A = trace ∧ project (U ∩ W) B = trace ∧ x = left A + right B) := by
  sorry

/-- If no cycle is split, finite attainable summary sets already add before convexifying. -/
theorem unsplitSummarySets {d k : ℕ} (E : EdgeSet) (group : Fin k → EdgeSet)
    (hEdges : ∀ e ∈ E, e.1 < e.2) (hPart : GroupPartition E group) (hCycles : Unsplit E group)
    (length : Row → ℕ) (feature : Edge → Alignment → Vec d) :
    summaries length feature E = minkowski (fun i => summaries length feature (group i)) := by
  sorry

/-- Convexification commutes with the independent sum. -/
theorem convexifyMinkowski {d k : ℕ} (pieces : Fin k → Set (Vec d)) :
    convexHull ℝ (minkowski pieces) = minkowski (fun i => convexHull ℝ (pieces i)) := by
  sorry

/-- Every choice of local support maximizers gives a global support maximizer. -/
theorem faceOfMinkowski {d k : ℕ} (pieces : Fin k → Set (Vec d)) (w : Vec d) :
    exposed (minkowski pieces) w = minkowski (fun i => exposed (pieces i) w) := by
  sorry

/-- A split cycle gives a true support gap with the common affine score and positive weights. -/
theorem splitCycleGap {k : ℕ} (E : EdgeSet) (group : Fin k → EdgeSet)
    (hEdges : ∀ e ∈ E, e.1 < e.2) (hPart : GroupPartition E group)
    (cycle : List Row) (hCycle : SimpleCycle E cycle)
    (hSplit : ∀ i, ¬ cycleEdges cycle ⊆ group i) :
    ∃ (seq : Row → List Bool) (weight : Edge → ℝ) (localAlignments : Fin k → Alignment),
      (∀ row, 1 ≤ (seq row).length ∧ (seq row).length ≤ 2) ∧
      (∀ e ∈ E, 0 < weight e) ∧
      (∀ i, WellFormed (graphRows (group i)) (fun row => (seq row).length) (localAlignments i)) ∧
      (∀ A, WellFormed (graphRows E) (fun row => (seq row).length) A →
        affineSummary seq weight E A <
          ∑ i, affineSummary seq weight (group i) (localAlignments i)) := by
  sorry

/-- The full cycle criterion for universal Minkowski factorization. -/
theorem universalFactorization {k : ℕ} (E : EdgeSet) (group : Fin k → EdgeSet)
    (hEdges : ∀ e ∈ E, e.1 < e.2) (hPart : GroupPartition E group) :
    Unsplit E group ↔
      ∀ (d : ℕ) (length : Row → ℕ) (feature : Edge → Alignment → Vec d),
        convexHull ℝ (summaries length feature E) =
          minkowski (fun i => convexHull ℝ (summaries length feature (group i))) := by
  sorry

end BlockFactorsChallenge
