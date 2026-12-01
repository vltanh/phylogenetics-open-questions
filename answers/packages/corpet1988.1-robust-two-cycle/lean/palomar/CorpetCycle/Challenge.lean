module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace CorpetCycle

open scoped BigOperators

abbrev Feature := Fin 7 → ℤ
abbrev Parameters := Fin 7 → ℝ
abbrev Cell := ℕ × ℕ
abbrev Trace := List Cell
abbrev Column := List ℕ
abbrev Profile := List Column

def center : Feature := ![16, 15, 1, 29, 9, 19, 13]

def eval (f : Feature) (θ : Parameters) : ℝ := ∑ k, (f k : ℝ) * θ k

def centerScore (f : Feature) : ℤ := ∑ k, f k * center k

def normOne (f : Feature) : ℤ := ∑ k, |f k|

/-- The open seven-dimensional box; all residue scores and the gap cost stay positive. -/
def InBox (θ : Parameters) : Prop := ∀ k, |θ k - (center k : ℝ)| < (4 : ℝ) / 5

/-- Exact integer certificate for strict dominance throughout the open box. -/
def Dominates (f g : Feature) : Prop :=
  0 < centerScore f - centerScore g ∧
  4 * normOne (f - g) ≤ 5 * (centerScore f - centerScore g)

def residueFeature (a b : ℕ) : Feature :=
  if a = 0 ∨ b = 0 then 0 else
  if a = 1 ∧ b = 1 then ![1,0,0,0,0,0,0] else
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then ![0,1,0,0,0,0,0] else
  if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then ![0,0,1,0,0,0,0] else
  if a = 2 ∧ b = 2 then ![0,0,0,1,0,0,0] else
  if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then ![0,0,0,0,1,0,0] else
  if a = 3 ∧ b = 3 then ![0,0,0,0,0,1,0] else 0

def columnFeature (a b : Column) : Feature :=
  a.foldl (fun f x => f + b.foldl (fun g y => g + residueFeature x y) 0) 0

def gapFeature (k : ℕ) : Feature := ![0,0,0,0,0,0,-(k : ℤ)]

def rows (P : Profile) : ℕ := (P.headD []).length

def jump (a b : Cell) : Bool := decide (a.1 + 1 < b.1) || decide (a.2 + 1 < b.2)

/-- Corpet's numerator: the denominator rows(P)*rows(Q) is constant in a merge. -/
def traceFeature (P Q : Profile) : Trace → Feature
  | [] => 0
  | c :: cs => columnFeature (P.getD c.1 []) (Q.getD c.2 []) +
      traceFeature P Q cs +
      match cs with
      | [] => 0
      | d :: _ => if jump c d then gapFeature (rows P * rows Q) else 0

/-- Legal suffixes of a matched-cell path: both coordinates increase;
    the path terminates on the last row or column. Fuel m+n is sufficient. -/
def suffixTraces (m n : ℕ) : ℕ → Cell → List Trace
  | 0, _ => []
  | fuel + 1, c =>
      if c.1 ≥ m ∨ c.2 ≥ n then [] else
      if c.1 + 1 = m ∨ c.2 + 1 = n then [[c]] else
      (List.range m).flatMap fun i =>
        (List.range n).flatMap fun j =>
          if c.1 < i ∧ c.2 < j then
            (suffixTraces m n fuel (i,j)).map (fun t => c :: t)
          else []

/-- A path starts on the first row or column, exactly as in the source. -/
def traces (m n : ℕ) : List Trace :=
  (List.range m).flatMap fun i =>
    (List.range n).flatMap fun j =>
      if i = 0 ∨ j = 0 then suffixTraces m n (m+n) (i,j) else []

def leftColumns (P Q : Profile) (i k : ℕ) : Profile :=
  ((P.drop i).take (k-i)).map (fun c => c ++ List.replicate (rows Q) 0)

def rightColumns (P Q : Profile) (j l : ℕ) : Profile :=
  ((Q.drop j).take (l-j)).map (fun c => List.replicate (rows P) 0 ++ c)

/-- Insert skipped profile columns without changing within-profile order. -/
def mergeFrom (P Q : Profile) : ℕ → ℕ → Trace → Profile
  | i, j, [] => leftColumns P Q i P.length ++ rightColumns P Q j Q.length
  | i, j, (k,l) :: rest => leftColumns P Q i k ++ rightColumns P Q j l ++
      [P.getD k [] ++ Q.getD l []] ++ mergeFrom P Q (k+1) (l+1) rest

def mergeTrace (P Q : Profile) (t : Trace) : Profile := mergeFrom P Q 0 0 t

/-- A finite maximum; ties retain the first element. The witness never uses a
    tie for a progressive merge or a guide-tree choice. -/
noncomputable def chooseMax {α : Type*} (score : α → ℝ) : List α → Option α
  | [] => none
  | a :: xs => match chooseMax score xs with
      | none => some a
      | some b => if score a < score b then some b else some a

noncomputable def optimalTrace (θ : Parameters) (P Q : Profile) : Trace :=
  (chooseMax (fun t => eval (traceFeature P Q t) θ)
    (traces P.length Q.length)).getD []

noncomputable def align (θ : Parameters) (P Q : Profile) : Profile :=
  mergeTrace P Q (optimalTrace θ P Q)

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

def leaves : Tree → List ℕ
  | .leaf i => [i]
  | .fork t u => leaves t ++ leaves u

def sequences : List (List ℕ) :=
  [[2,3,1,1,3], [1,2,3,3,3], [1,2,1,2,3], [3,1,2,1,2,1,3]]

def sequenceProfile (i : ℕ) : Profile := (sequences.getD i []).map (fun a => [a])

noncomputable def progressive (θ : Parameters) : Tree → Profile
  | .leaf i => sequenceProfile i
  | .fork t u => align θ (progressive θ t) (progressive θ u)

def canonical (t : Tree) (P : Profile) : Profile :=
  P.map fun c => (List.range 4).map fun i => c.getD ((leaves t).idxOf i) 0

/-- Remove double-gap columns before scoring a pairwise projection. -/
def projectedColumns (P : Profile) (i j : ℕ) : List Cell :=
  (P.map (fun c => (c.getD i 0,c.getD j 0))).filter
    (fun c => !(c.1 == 0 && c.2 == 0))

/-- Both terminal regions, before the first and after the last joint residue,
    are free. A projection with no joint residue has score zero. -/
def internalColumns (cs : List Cell) : List Cell :=
  ((cs.dropWhile (fun c => c.1 == 0 || c.2 == 0)).reverse.dropWhile
    (fun c => c.1 == 0 || c.2 == 0)).reverse

/-- Count every internal gap run separately, including alternating opposing
    runs in arbitrary projected alignments. -/
def pairFeatureRuns : Bool → Bool → List Cell → Feature
  | _, _, [] => 0
  | px, py, c :: cs =>
      let gx := c.1 == 0
      let gy := c.2 == 0
      residueFeature c.1 c.2 +
        gapFeature ((if gx && !px then 1 else 0) + (if gy && !py then 1 else 0)) +
        pairFeatureRuns gx gy cs

def pairFeature (P : Profile) (i j : ℕ) : Feature :=
  pairFeatureRuns false false (internalColumns (projectedColumns P i j))

def pairs (n : ℕ) : List Cell :=
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if i < j then some (i,j) else none

noncomputable def clusterScore (s : ℕ → ℕ → ℝ) (C : List Tree) (p : Cell) : ℝ :=
  let a := leaves (C.getD p.1 (.leaf 0))
  let b := leaves (C.getD p.2 (.leaf 0))
  (a.map (fun i => (b.map (fun j => s i j)).sum)).sum /
    ((a.length : ℝ) * (b.length : ℝ))

/-- The original matrix update keeps the merged cluster in slot i and removes j. -/
def mergeClusters (C : List Tree) (p : Cell) : List Tree :=
  C.zipIdx.filterMap fun z =>
    if z.2 = p.1 then some (.fork (C.getD p.1 (.leaf 0)) (C.getD p.2 (.leaf 0)))
    else if z.2 = p.2 then none else some z.1

noncomputable def agglomerate (s : ℕ → ℕ → ℝ) : ℕ → List Tree → Tree
  | 0, C => C.headD (.leaf 0)
  | fuel + 1, C => match chooseMax (clusterScore s C) (pairs C.length) with
      | none => C.headD (.leaf 0)
      | some p => agglomerate s fuel (mergeClusters C p)

def initialClusters : List Tree := [.leaf 0, .leaf 1, .leaf 2, .leaf 3]

noncomputable def guide (s : ℕ → ℕ → ℝ) : Tree := agglomerate s 3 initialClusters

noncomputable def next (θ : Parameters) (t : Tree) : Tree :=
  let P := canonical t (progressive θ t)
  guide (fun i j => eval (pairFeature P i j) θ)

noncomputable def pairOptimum (θ : Parameters) (i j : ℕ) : ℝ :=
  eval (traceFeature (sequenceProfile i) (sequenceProfile j)
    (optimalTrace θ (sequenceProfile i) (sequenceProfile j))) θ

noncomputable def initialTree (θ : Parameters) : Tree := guide (pairOptimum θ)

noncomputable def orbit (θ : Parameters) : ℕ → Tree
  | 0 => initialTree θ
  | n+1 => next θ (orbit θ n)

def cherry : Tree := .fork (.leaf 2) (.leaf 3)
def treeA : Tree := .fork (.fork (.leaf 0) cherry) (.leaf 1)
def treeB : Tree := .fork (.leaf 0) (.fork (.leaf 1) cherry)

def t23 : Trace := [(0,1),(1,2),(2,3),(3,4),(4,6)]
def p23 : Profile := mergeTrace (sequenceProfile 2) (sequenceProfile 3) t23

def t023 : Trace := [(0,2),(1,3),(2,4),(3,5),(4,6)]
def p023 : Profile := mergeTrace (sequenceProfile 0) p23 t023

def tA : Trace := [(1,0),(2,1),(3,2),(4,3),(6,4)]
def rawA : Profile := mergeTrace p023 (sequenceProfile 1) tA

def t123 : Trace := [(0,3),(1,4),(2,5),(3,6)]
def p123 : Profile := mergeTrace (sequenceProfile 1) p23 t123

def tB : Trace := [(0,2),(1,3),(2,4),(3,5),(4,6)]
def rawB : Profile := mergeTrace (sequenceProfile 0) p123 tB

def alignmentA : Profile :=
  [[0,0,0,3],[0,1,1,1],[2,2,2,2],[3,3,1,1],[1,3,2,2],[1,0,0,1],[3,3,3,3]]
def alignmentB : Profile :=
  [[0,0,0,3],[0,0,1,1],[2,0,2,2],[3,1,1,1],[1,2,2,2],[1,3,0,1],[3,3,3,3],[0,3,0,0]]

def mergeCertificates : List (Profile × Profile × Trace) :=
  [(sequenceProfile 2,sequenceProfile 3,t23),
   (sequenceProfile 0,p23,t023),
   (p023,sequenceProfile 1,tA),
   (sequenceProfile 1,p23,t123),
   (sequenceProfile 0,p123,tB)]

def CertifiedMerge (P Q : Profile) (t : Trace) : Prop :=
  t ∈ traces P.length Q.length ∧
  ∀ u ∈ traces P.length Q.length, u ≠ t →
    Dominates (traceFeature P Q t) (traceFeature P Q u)

def initialFeature (i j : ℕ) : Feature :=
  if (i,j) = (0,1) then ![0,0,1,1,0,2,-1] else
  if (i,j) = (0,2) then ![1,2,0,0,1,1,0] else
  if (i,j) = (0,3) then ![1,1,1,1,0,1,0] else
  if (i,j) = (1,2) then ![1,0,1,1,1,1,0] else
  if (i,j) = (1,3) then ![1,0,1,1,0,1,0] else
  if (i,j) = (2,3) then ![2,0,0,2,0,1,-1] else 0

def CertifiedInitial (i j : ℕ) : Prop :=
  (∃ t ∈ traces (sequenceProfile i).length (sequenceProfile j).length,
      traceFeature (sequenceProfile i) (sequenceProfile j) t = initialFeature i j) ∧
  ∀ t ∈ traces (sequenceProfile i).length (sequenceProfile j).length,
    traceFeature (sequenceProfile i) (sequenceProfile j) t = initialFeature i j ∨
    Dominates (initialFeature i j) (traceFeature (sequenceProfile i) (sequenceProfile j) t)

def FirstCertificate (F : ℕ → ℕ → Feature) : Prop :=
  ∀ p ∈ pairs 4, p ≠ (2,3) → Dominates (F 2 3) (F p.1 p.2)

def GuideACertificate (F : ℕ → ℕ → Feature) : Prop :=
  FirstCertificate F ∧
  Dominates (F 0 2 + F 0 3) (F 1 2 + F 1 3) ∧
  Dominates (F 0 2 + F 0 3) (F 0 1 + F 0 1)

def GuideBCertificate (F : ℕ → ℕ → Feature) : Prop :=
  FirstCertificate F ∧
  Dominates (F 1 2 + F 1 3) (F 0 2 + F 0 3) ∧
  Dominates (F 1 2 + F 1 3) (F 0 1 + F 0 1)

noncomputable def sumPairs (θ : Parameters) (P : Profile) : ℝ :=
  ((pairs 4).map fun p => eval (pairFeature P p.1 p.2) θ).sum

def centerParameters : Parameters := fun i => (center i : ℝ)

/-- A boundary point: the two alternative second cluster merges tie. -/
noncomputable def boundaryParameters : Parameters := ![(76:ℝ)/5, (79:ℝ)/5, 1, 29, (41:ℝ)/5, 19, 13]

namespace Uniform

def values : Feature := ![11,1,1,11,1,11,14]
def parameters : Parameters := fun i => (values i : ℝ)
def integerScore (f : Feature) : ℤ := ∑ k, f k * values k

def words : List (List ℕ) :=
  [[3,3,2,3,1,2],[3,3,2,1,2,3],[1,3,1,2,2,2],[1,2,3,1]]
def profile (i : ℕ) : Profile := (words.getD i []).map (fun a => [a])

noncomputable def progressive : Tree → Profile
  | .leaf i => profile i
  | .fork t u => align parameters (progressive t) (progressive u)

noncomputable def next (t : Tree) : Tree :=
  guide (fun i j => eval (pairFeature (canonical t (progressive t)) i j) parameters)

noncomputable def pairOptimum (i j : ℕ) : ℝ :=
  eval (traceFeature (profile i) (profile j) (optimalTrace parameters (profile i) (profile j))) parameters

noncomputable def initialTree : Tree := guide pairOptimum

def cherry : Tree := .fork (.leaf 0) (.leaf 1)
def startTree : Tree := .fork (.fork cherry (.leaf 2)) (.leaf 3)
def treeU : Tree := .fork cherry (.fork (.leaf 2) (.leaf 3))
def treeV : Tree := .fork (.fork cherry (.leaf 3)) (.leaf 2)

def t01 : Trace := [(0,0),(1,1),(2,2),(4,3),(5,4)]
def p01 : Profile := mergeTrace (profile 0) (profile 1) t01

def t012 : Trace := [(2,0),(3,1),(4,2),(5,3),(6,4)]
def p012 : Profile := mergeTrace p01 (profile 2) t012

def tStart : Trace := [(1,0),(2,1),(3,2),(4,3)]
def rawStart : Profile := mergeTrace p012 (profile 3) tStart

def t23 : Trace := [(2,0),(3,1),(4,2),(5,3)]
def p23 : Profile := mergeTrace (profile 2) (profile 3) t23

def tU : Trace := [(2,0),(3,1),(4,2),(5,3),(6,4)]
def rawU : Profile := mergeTrace p01 p23 tU

def t013 : Trace := [(1,0),(2,1),(3,2),(4,3)]
def p013 : Profile := mergeTrace p01 (profile 3) t013

def tV : Trace := [(2,0),(3,1),(4,2),(5,3),(6,4)]
def rawV : Profile := mergeTrace p013 (profile 2) tV

def alignmentU : Profile :=
  [[3,3,0,0],[3,3,0,0],[2,2,1,0],[3,0,3,0],[1,1,1,1],[2,2,2,2],[0,3,2,3],[0,0,2,1]]
def alignmentV : Profile :=
  [[3,3,0,0],[3,3,0,1],[2,2,1,2],[3,0,3,3],[1,1,1,1],[2,2,2,0],[0,3,2,0],[0,0,2,0]]

def certificates : List (Profile × Profile × Trace) :=
  [(profile 0,profile 1,t01),(p01,profile 2,t012),(p012,profile 3,tStart),
   (profile 2,profile 3,t23),(p01,p23,tU),(p01,profile 3,t013),(p013,profile 2,tV)]

def ExactMerge (P Q : Profile) (t : Trace) : Prop :=
  t ∈ traces P.length Q.length ∧ ∀ u ∈ traces P.length Q.length, u ≠ t →
    integerScore (traceFeature P Q u) < integerScore (traceFeature P Q t)

def initialValue (i j : ℕ) : ℤ :=
  if (i,j) = (0,1) then 41 else if (i,j) = (0,2) then 34 else
  if (i,j) = (0,3) then 34 else if (i,j) = (1,2) then 35 else
  if (i,j) = (1,3) then 33 else if (i,j) = (2,3) then 24 else 0

def ExactInitial (i j : ℕ) : Prop :=
  (∃ t ∈ traces (profile i).length (profile j).length,
      integerScore (traceFeature (profile i) (profile j) t) = initialValue i j) ∧
  ∀ t ∈ traces (profile i).length (profile j).length,
    integerScore (traceFeature (profile i) (profile j) t) ≤ initialValue i j

end Uniform

end CorpetCycle
-- END SHARED DEFINITIONS

namespace CorpetCycleChallenge

open CorpetCycle

theorem dominance_sound {f g : Feature} {θ : Parameters}
    (hθ : InBox θ) (h : Dominates f g) : eval g θ < eval f θ := by
  sorry

theorem parameters_positive {θ : Parameters} (hθ : InBox θ) : ∀ i, 0 < θ i := by
  sorry

theorem merge_certificates :
    ∀ c ∈ mergeCertificates, CertifiedMerge c.1 c.2.1 c.2.2 := by
  sorry

theorem initial_certificates : ∀ p ∈ pairs 4, CertifiedInitial p.1 p.2 := by
  sorry

theorem guide_certificates :
    GuideACertificate initialFeature ∧
    GuideBCertificate (pairFeature alignmentA) ∧
    GuideACertificate (pairFeature alignmentB) := by
  sorry

theorem reconstructed_alignments :
    canonical treeA rawA = alignmentA ∧ canonical treeB rawB = alignmentB := by
  sorry

theorem center_certificate_values :
    (mergeCertificates.map (fun c => centerScore (traceFeature c.1 c.2.1 c.2.2))) =
      [96,144,177,129,180] ∧
    ((pairs 4).map (fun p => centerScore (initialFeature p.1 p.2))) =
      [55,74,80,74,65,96] ∧
    ((pairs 4).map (fun p => centerScore (pairFeature alignmentA p.1 p.2))) =
      [55,51,80,74,61,96] ∧
    ((pairs 4).map (fun p => centerScore (pairFeature alignmentB p.1 p.2))) =
      [36,51,80,51,65,96] := by
  sorry

theorem robust_alignments {θ : Parameters} (hθ : InBox θ) :
    canonical treeA (progressive θ treeA) = alignmentA ∧
    canonical treeB (progressive θ treeB) = alignmentB := by
  sorry

theorem robust_initialization {θ : Parameters} (hθ : InBox θ) : initialTree θ = treeA := by
  sorry

theorem robust_cycle {θ : Parameters} (hθ : InBox θ) :
    next θ treeA = treeB ∧ next θ treeB = treeA := by
  sorry

theorem orbit_alternates {θ : Parameters} (hθ : InBox θ) (n : ℕ) :
    orbit θ (2*n) = treeA ∧ orbit θ (2*n+1) = treeB := by
  sorry

theorem not_eventually_constant {θ : Parameters} (hθ : InBox θ) :
    ¬∃ N t, ∀ n ≥ N, orbit θ n = t := by
  sorry

theorem no_strict_potential {θ : Parameters} (hθ : InBox θ) :
    ¬∃ V : Tree → ℝ, ∀ t, next θ t ≠ t → V t < V (next θ t) := by
  sorry

theorem no_strict_decreasing_potential {θ : Parameters} (hθ : InBox θ) :
    ¬∃ V : Tree → ℝ, ∀ t, next θ t ≠ t → V (next θ t) < V t := by
  sorry

theorem center_score_drop :
    sumPairs centerParameters alignmentA = 417 ∧
    sumPairs centerParameters alignmentB = 379 ∧
    sumPairs centerParameters alignmentB < sumPairs centerParameters alignmentA := by
  sorry

theorem boundary_tie :
    (∀ i, |boundaryParameters i - (center i : ℝ)| ≤ (4:ℝ)/5) ∧
    eval (pairFeature alignmentA 0 2 + pairFeature alignmentA 0 3) boundaryParameters =
    eval (pairFeature alignmentA 1 2 + pairFeature alignmentA 1 3) boundaryParameters := by
  sorry

end CorpetCycleChallenge

namespace CorpetCycleUniformChallenge

open CorpetCycle (pairs pairFeature sumPairs)
open CorpetCycle.Uniform

theorem exact_certificates : ∀ c ∈ certificates, ExactMerge c.1 c.2.1 c.2.2 := by
  sorry

theorem exact_initial_certificates : ∀ p ∈ pairs 4, ExactInitial p.1 p.2 := by
  sorry

theorem uniform_guide_strict :
    (∀ p ∈ pairs 4, p ≠ (0,1) → initialValue p.1 p.2 < initialValue 0 1) ∧
    (∀ p ∈ pairs 4, p ≠ (0,1) →
      integerScore (pairFeature alignmentU p.1 p.2) < integerScore (pairFeature alignmentU 0 1)) ∧
    (∀ p ∈ pairs 4, p ≠ (0,1) →
      integerScore (pairFeature alignmentV p.1 p.2) < integerScore (pairFeature alignmentV 0 1)) ∧
    initialValue 0 3 + initialValue 1 3 < initialValue 0 2 + initialValue 1 2 ∧
    2 * initialValue 2 3 < initialValue 0 2 + initialValue 1 2 ∧
    integerScore (pairFeature alignmentU 0 2) + integerScore (pairFeature alignmentU 1 2) <
      integerScore (pairFeature alignmentU 0 3) + integerScore (pairFeature alignmentU 1 3) ∧
    2 * integerScore (pairFeature alignmentU 2 3) <
      integerScore (pairFeature alignmentU 0 3) + integerScore (pairFeature alignmentU 1 3) ∧
    integerScore (pairFeature alignmentV 0 2) + integerScore (pairFeature alignmentV 1 2) <
      2 * integerScore (pairFeature alignmentV 2 3) ∧
    integerScore (pairFeature alignmentV 0 3) + integerScore (pairFeature alignmentV 1 3) <
      2 * integerScore (pairFeature alignmentV 2 3) := by
  sorry

theorem uniform_cycle :
    initialTree = startTree ∧ next startTree = treeU ∧
    next treeU = treeV ∧ next treeV = treeU ∧ treeU ≠ treeV := by
  sorry

theorem uniform_scores :
    sumPairs parameters alignmentU = 164 ∧ sumPairs parameters alignmentV = 151 := by
  sorry

end CorpetCycleUniformChallenge
