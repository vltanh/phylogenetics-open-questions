import Mathlib

open MeasureTheory
open scoped ENNReal

namespace TimedPstd

abbrev Clade (m : ℕ) := Finset (Fin m)
abbrev PairMerge (m : ℕ) := Clade m × Clade m
abbrev Ranking (m : ℕ) := Fin (m - 1) → PairMerge m
abbrev Dates (m : ℕ) := Fin (m - 1) → ℝ
abbrev Genealogy (m : ℕ) := Ranking m × Dates m

instance (m : ℕ) : MeasurableSpace (Ranking m) := ⊤

noncomputable def reference (m : ℕ) : Measure (Genealogy m) :=
  Measure.count.prod volume

structure PulseModel (m k : ℕ) where
  initial : Fin m → Fin k
  rates : ℕ → Fin k → ℝ
  boundary : List ℝ
  kernel : ℕ → Fin k → Fin k → ℝ
  root : Fin k
  dates_ordered : boundary.Pairwise (· ≤ ·)
  dates_nonneg : ∀ t ∈ boundary, 0 ≤ t
  rates_pos : ∀ i u, 0 < rates i u
  kernel_nonneg : ∀ i u v, 0 ≤ kernel i u v
  kernel_stochastic : ∀ i u, (∑ v, kernel i u v) = 1
  root_without_boundary : boundary = [] → ∀ i, initial i = root
  final_transfer : boundary ≠ [] →
    ∀ u v, kernel (boundary.length - 1) u v = if v = root then 1 else 0

def initialClades (m : ℕ) : List (Clade m) :=
  List.ofFn fun i : Fin m => {i}

def merged (clades : List (Clade m)) (pair : PairMerge m) : List (Clade m) :=
  (clades.filter fun c => decide (c ≠ pair.1 ∧ c ≠ pair.2)) ++ [pair.1 ∪ pair.2]

def validRank (clades : List (Clade m)) (merges : List (PairMerge m)) : Prop :=
  match merges with
  | [] => clades.length = 1
  | pair :: more =>
    pair.1 ≠ pair.2 ∧ pair.1 ∈ clades ∧ pair.2 ∈ clades ∧
      (∃ a ∈ pair.1, ∀ b ∈ pair.2, a < b) ∧
      validRank (merged clades pair) more

def admissible (g : Genealogy m) : Prop :=
  validRank (initialClades m) (List.ofFn g.1) ∧
  (∀ i, 0 < g.2 i) ∧ StrictMono g.2

inductive ScanEvent (m : ℕ)
  | boundary (time : ℝ)
  | merge (time : ℝ) (pair : PairMerge m)

def ScanEvent.time : ScanEvent m → ℝ
  | .boundary t | .merge t _ => t

abbrev ScanIndex (M : PulseModel m k) := Fin M.boundary.length ⊕ Fin (m - 1)

def indexedEvent (M : PulseModel m k) (g : Genealogy m) : ScanIndex M → ScanEvent m
  | .inl j => .boundary (M.boundary.get j)
  | .inr j => .merge (g.2 j) (g.1 j)

noncomputable def orderedIndices (M : PulseModel m k) (g : Genealogy m) : List (ScanIndex M) :=
  ((List.finRange M.boundary.length).map Sum.inl ++ (List.finRange (m - 1)).map Sum.inr)
    |>.mergeSort (fun x y => decide ((indexedEvent M g x).time ≤ (indexedEvent M g y).time))

noncomputable def chronological (M : PulseModel m k) (g : Genealogy m) :
    List (ScanEvent m) :=
  (orderedIndices M g).map (indexedEvent M g)

def ScanEvent.shape : ScanEvent m → Option (PairMerge m)
  | .boundary _ => none
  | .merge _ p => some p

noncomputable def holding (M : PulseModel m k) (epoch : ℕ)
    (clades : List (Clade m)) (assignment : Clade m → Fin k) : ℝ :=
  ∑ pop, M.rates epoch pop *
    ((clades.filter fun c => decide (assignment c = pop)).length.choose 2 : ℝ)

noncomputable def scan (M : PulseModel m k) (events : List (ScanEvent m))
    (clades : List (Clade m)) (assignment : Clade m → Fin k) (epoch : ℕ) (now : ℝ) : ℝ :=
  match events with
  | [] => if clades.length = 1 then 1 else 0
  | event :: more =>
    if clades.length = 1 then 1 else
    let survive := Real.exp (-(event.time - now) * holding M epoch clades assignment)
    match event with
    | .boundary t =>
      survive * ∑ next : Clade m → Fin k,
        (if ∀ c ∉ clades, next c = M.root then
          (clades.map fun c => M.kernel epoch (assignment c) (next c)).prod *
            scan M more clades next (epoch + 1) t
        else 0)
    | .merge t pair =>
      let u := assignment pair.1
      if u = assignment pair.2 then
        let next := fun c => if c = pair.1 ∪ pair.2 then u else assignment c
        survive * M.rates epoch u * scan M more (merged clades pair) next epoch t
      else 0

noncomputable def density (M : PulseModel m k) (g : Genealogy m) : ℝ := by
  classical
  exact if admissible g then
    let assign := fun c => (List.finRange m).foldl
      (fun found i => if c = {i} then M.initial i else found) M.root
    scan M (chronological M g) (initialClades m) assign 0 0
  else 0

def offBoundary (M : PulseModel m k) (g : Genealogy m) : Prop :=
  ∀ i, g.2 i ∉ M.boundary

def sameCell (M : PulseModel m k) (g h : Genealogy m) : Prop :=
  admissible g ∧ admissible h ∧ offBoundary M g ∧ offBoundary M h ∧
  g.1 = h.1 ∧ (∀ i t, t ∈ M.boundary → (g.2 i < t ↔ h.2 i < t))

noncomputable def mixture (p q : Genealogy m → ℝ) (g : Genealogy m) : ℝ :=
  (p g + q g) / 2

noncomputable def hellingerSq (p q : Genealogy m → ℝ) : ℝ :=
  ∫ g, (Real.sqrt (p g) - Real.sqrt (q g)) ^ 2 / 2 ∂ reference m

noncomputable def klMass (p q : ℝ) : ℝ≥0∞ :=
  if q = 0 then (if p > 0 then ⊤ else 0)
  else if p = 0 then ENNReal.ofReal q
  else ENNReal.ofReal (p * Real.log (p / q) - p + q)

noncomputable def directedKL (p q : Genealogy m → ℝ) : ℝ≥0∞ :=
  ∫⁻ g, klMass (p g) (q g) ∂ reference m

noncomputable def jsScore (r : ℝ) : ℝ :=
  Real.log 2 + r * Real.log r + (1 - r) * Real.log (1 - r)

noncomputable def hScore (r : ℝ) : ℝ :=
  1 - 2 * Real.sqrt (r * (1 - r))

noncomputable def shiftedExp (a rate t : ℝ) : ℝ :=
  if a < t then rate * Real.exp (-rate * (t - a)) else 0

end TimedPstd
