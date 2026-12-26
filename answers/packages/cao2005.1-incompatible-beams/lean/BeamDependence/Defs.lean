module
public import Mathlib

@[expose] public section
namespace BeamDependence

structure Scoring where
  matchScore : ℤ
  mismatchScore : ℤ
  indelScore : ℤ

def sourceScoring : Scoring := ⟨8, -5, -3⟩

def scoreRange (s : Scoring) : Prop :=
  0 < s.mismatchScore - 2 * s.indelScore ∧
  4 * (s.mismatchScore - 2 * s.indelScore) < s.matchScore - s.mismatchScore

abbrev PairColumn := Option Char × Option Char
abbrev PairAlignment := List PairColumn

def validPair (a b : List Char) (alignment : PairAlignment) : Prop :=
  alignment.filterMap Prod.fst = a ∧ alignment.filterMap Prod.snd = b ∧
    (none, none) ∉ alignment

def pairColumnScore (scoring : Scoring) : PairColumn → ℤ
  | (some a, some b) => if a = b then scoring.matchScore else scoring.mismatchScore
  | (none, none) => 0
  | _ => scoring.indelScore

def pairScore (scoring : Scoring) (alignment : PairAlignment) : ℤ :=
  (alignment.map (pairColumnScore scoring)).sum

def optimalPair (scoring : Scoring) (a b : List Char) (alignment : PairAlignment) : Prop :=
  validPair a b alignment ∧
    ∀ rival, validPair a b rival → pairScore scoring rival ≤ pairScore scoring alignment

def exactLetter (alignment : PairAlignment) (column : ℕ) : Option Char :=
  match alignment[column]? with
  | some (some a, some b) => if a = b then some a else none
  | _ => none

structure BeamSource where
  word : List Char
  column : ℕ

def maximalRun (alignment : PairAlignment) (source : BeamSource) : Prop :=
  source.word ≠ [] ∧
    (∀ i, i < source.word.length → exactLetter alignment (source.column + i) = source.word[i]?) ∧
    (source.column = 0 ∨ exactLetter alignment (source.column - 1) = none) ∧
    exactLetter alignment (source.column + source.word.length) = none

abbrev Rows (k : ℕ) := Fin k → List Char
abbrev Alignment (k : ℕ) := List (Fin k → Option Char)

structure Anchor (k : ℕ) where
  word : List Char
  start : Fin k → ℕ

def validAnchor {k : ℕ} (rows : Rows k) (beam : Anchor k) : Prop :=
  beam.word ≠ [] ∧
  ∀ i, ((rows i).drop (beam.start i)).take beam.word.length = beam.word

def beforeEachRow {k : ℕ} (a b : Anchor k) : Prop :=
  ∀ i, a.start i + a.word.length ≤ b.start i

def disjointInRows {k : ℕ} (a b : Anchor k) : Prop :=
  ∀ i, a.start i + a.word.length ≤ b.start i ∨ b.start i + b.word.length ≤ a.start i

def channel {k : ℕ} (rows : Rows k) (θ : ℕ) (source : BeamSource) (beam : Anchor k) : Prop :=
  validAnchor rows beam ∧ beam.word = source.word ∧
    ∀ i, beam.start i ≤ source.column + θ ∧ source.column ≤ beam.start i + θ

def harvested {k : ℕ} (rows : Rows k) (scoring : Scoring) (pairs : List (Fin k × Fin k))
    (source : BeamSource) : Prop :=
  ∃ e ∈ pairs, ∃ alignment,
    optimalPair scoring (rows e.1) (rows e.2) alignment ∧ maximalRun alignment source

def strongest {k : ℕ} (rows : Rows k) (scoring : Scoring) (pairs : List (Fin k × Fin k))
    (θ : ℕ) (beam : Anchor k) : Prop :=
  (∃ source, harvested rows scoring pairs source ∧ channel rows θ source beam) ∧
  ∀ other source, harvested rows scoring pairs source → channel rows θ source other →
    other.word.length ≤ beam.word.length

def validAlignment {k : ℕ} (rows : Rows k) (A : Alignment k) : Prop :=
  (∀ i, A.filterMap (fun col => col i) = rows i) ∧
  ∀ col ∈ A, ∃ i, col i ≠ none

def containsAt {k : ℕ} (A : Alignment k) (i : Fin k) (residue column : ℕ) : Prop :=
  ((A.take column).filterMap (fun col => col i)).length = residue ∧
  ∃ col, A[column]? = some col ∧ col i ≠ none

def keeps {k : ℕ} (A : Alignment k) (a : Anchor k) : Prop :=
  ∃ column, ∀ i j, j < a.word.length → containsAt A i (a.start i + j) (column + j)

def baseRows : Rows 4 :=
  !["AAKQLWAA".toList, "LWKQCCCC".toList, "GGGGLWKQ".toList, "CCCCKQLWGGGG".toList]

def paddedRows (n : ℕ) : Rows 4 :=
  fun i =>
    let extra := List.replicate n (!['D', 'E', 'F', 'H'] i)
    extra ++ baseRows i ++ extra

def firstPairs : List (Fin 4 × Fin 4) := [(0, 1), (2, 3)]
def secondPairs : List (Fin 4 × Fin 4) := [(0, 2), (1, 3)]

def kqBeam (n : ℕ) : Anchor 4 := ⟨"KQ".toList, fun i => n + ![2, 2, 6, 4] i⟩
def lwBeam (n : ℕ) : Anchor 4 := ⟨"LW".toList, fun i => n + ![4, 0, 4, 6] i⟩

def paddedPairColumns (a b : String) : PairAlignment :=
  List.zipWith
    (fun x y => (if x = '-' then none else some x, if y = '-' then none else some y))
    a.toList b.toList

def sourceCases : Fin 4 → Fin 4 × Fin 4 × PairAlignment × ℤ × List Char × ℕ :=
  ![(0, 1, paddedPairColumns "AAKQLWAA" "LWKQCCCC", -14, "KQ".toList, 2),
    (0, 2, paddedPairColumns "AAKQLWAA" "GGGGLWKQ", -14, "LW".toList, 4),
    (2, 3, paddedPairColumns "--------GGGGLWKQ" "CCCCKQLWGGGG----", -4, "GGGG".toList, 8),
    (1, 3, paddedPairColumns "LWKQCCCC--------" "----CCCCKQLWGGGG", -4, "CCCC".toList, 4)]

def casePair (idx : Fin 4) : Fin 4 × Fin 4 :=
  let (i, j, _, _, _, _) := sourceCases idx
  (i, j)

def caseSource (idx : Fin 4) : BeamSource :=
  let (_, _, _, _, word, column) := sourceCases idx
  ⟨word, column⟩

def scheduleCases (second all : Bool) : List (Fin 4) :=
  if second then (if all then [1, 3] else [1]) else (if all then [0, 2] else [0])

def paddedColumn (i : Fin 4) : Option Char := some (!['D', 'E', 'F', 'H'] i)

def alignmentColumns (width : ℕ) (rows : Fin 4 → String) : Alignment 4 :=
  (List.range width).map fun j i =>
    match (rows i).toList[j]? with
    | some '-' => none
    | value => value

def kqCompletion : Alignment 4 :=
  alignmentColumns 14 !["AA----KQLWAA--", "LW----KQCCCC--", "GGGGLWKQ------", "CCCC--KQLWGGGG"]

def lwCompletion : Alignment 4 :=
  alignmentColumns 14 !["AAKQ--LWAA----", "------LWKQCCCC", "GGGG--LWKQ----", "CCCCKQLWGGGG--"]

def paddedCompletion (n : ℕ) (A : Alignment 4) : Alignment 4 :=
  List.replicate n paddedColumn ++ (A ++ List.replicate n paddedColumn)

end BeamDependence
