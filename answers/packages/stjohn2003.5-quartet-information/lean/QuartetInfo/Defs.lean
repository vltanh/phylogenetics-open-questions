module

public import Mathlib

@[expose] public section

open scoped BigOperators

noncomputable section

namespace QuartetInfo

local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Dissimilarity (n : ℕ) := Pair n → ℝ
abbrev Quartet (n : ℕ) := Fin 4 ↪ Fin n
abbrev Cluster (n : ℕ) := Finset (Fin n)
abbrev Candidate (n : ℕ) := Cluster n × Cluster n

def atPair {n : ℕ} (d : Dissimilarity n) (i j : Fin n) : ℝ :=
  if h : i < j then d ⟨(i, j), h⟩
  else if h' : j < i then d ⟨(j, i), h'⟩
  else 0

def atNat {n : ℕ} (d : Dissimilarity n) (i j : ℕ) : ℝ :=
  if hi : i < n then
    if hj : j < n then atPair d ⟨i, hi⟩ ⟨j, hj⟩ else 0
  else 0

def pendant {n : ℕ} (a : Fin n → ℝ) : Dissimilarity n :=
  fun p => a p.val.1 + a p.val.2

def IsPendant {n : ℕ} (d : Dissimilarity n) : Prop :=
  ∃ a, d = pendant a

def pairSums {n : ℕ} (d : Dissimilarity n) (S : Quartet n) (t : Fin 3) : ℝ :=
  let e := fun i j : Fin 4 => atPair d (S i) (S j)
  if t = 0 then e 0 1 + e 2 3 else
  if t = 1 then e 0 2 + e 1 3 else e 0 3 + e 1 2

def SameContrasts {n : ℕ} (d e : Dissimilarity n) : Prop :=
  ∀ (S : Quartet n) (s t : Fin 3),
    pairSums d S s - pairSums d S t = pairSums e S s - pairSums e S t

def SameRanks {n : ℕ} (d e : Dissimilarity n) : Prop :=
  ∀ (S : Quartet n) (s t : Fin 3),
    pairSums d S s < pairSums d S t ↔ pairSums e S s < pairSums e S t

def StrictRanks {n : ℕ} (d : Dissimilarity n) : Prop :=
  ∀ (S : Quartet n) (s t : Fin 3), s ≠ t → pairSums d S s ≠ pairSums d S t

def anchor {n : ℕ} (d : Dissimilarity n) : ℝ :=
  (atNat d 0 1 + atNat d 0 2 - atNat d 1 2) / 2

def normalized {n : ℕ} (d : Dissimilarity n) : Dissimilarity n :=
  d - pendant (fun i => if i.val = 0 then anchor d else atNat d 0 i.val - anchor d)

abbrev Coordinate (n : ℕ) :=
  {p : Pair n // p.val.1.val ≠ 0 ∧ ¬ (p.val.1.val = 1 ∧ p.val.2.val = 2)}

def sparse {n : ℕ} (d : Dissimilarity n) (p : Coordinate n) : ℝ :=
  let i := p.val.val.1.val
  let j := p.val.val.2.val
  if i = 1 then
    atNat d 0 2 + atNat d 1 j - (atNat d 0 j + atNat d 1 2)
  else if i = 2 then
    atNat d 0 1 + atNat d 2 j - (atNat d 0 j + atNat d 1 2)
  else
    atNat d 0 1 + atNat d i j - (atNat d 0 i + atNat d 1 j)

def reconstruct {n : ℕ} (sums : Coordinate n → ℝ) (p : Pair n) : ℝ :=
  if h : p.val.1.val ≠ 0 ∧ ¬ (p.val.1.val = 1 ∧ p.val.2.val = 2) then
    let value := sums ⟨p, h⟩
    if p.val.1.val ≤ 2 then value
    else value + (if h' : 1 < p.val.2.val ∧ p.val.2.val < n ∧
        p.val.2.val ≠ 2 then
      sums ⟨⟨(⟨1, by omega⟩, p.val.2), h'.1⟩, by
        exact ⟨by change (1 : ℕ) ≠ 0; decide, fun h'' => h'.2.2 h''.2⟩⟩
    else 0)
  else 0

def StrictMetric {n : ℕ} (d : Dissimilarity n) : Prop :=
  (∀ p, 0 < d p) ∧ ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
    atPair d i k < atPair d i j + atPair d j k

structure JoinState (n : ℕ) where
  active : Finset (Cluster n)
  d : Cluster n → Cluster n → ℝ

def initial {n : ℕ} (d : Dissimilarity n) : JoinState n :=
  ⟨Finset.univ.image (fun i => {i}), fun a b =>
    ∑ i ∈ a, ∑ j ∈ b, atPair d i j⟩

def criterion {n : ℕ} (t : JoinState n) (p : Candidate n) : ℝ :=
  ((t.active.card : ℝ) - 2) * t.d p.1 p.2 -
    (∑ a ∈ t.active, t.d p.1 a) - ∑ a ∈ t.active, t.d p.2 a

def minimizingPairs {n : ℕ} (t : JoinState n) : Finset (Candidate n) :=
  let candidates := (t.active ×ˢ t.active).filter fun p => p.1 ≠ p.2
  candidates.filter fun p => ∀ q ∈ candidates, criterion t p ≤ criterion t q

structure TieRule (n : ℕ) where
  choose : Finset (Candidate n) → Option (Candidate n)
  some_of_nonempty : ∀ pset, pset.Nonempty →
    ∃ p ∈ pset, choose pset = some p

def join {n : ℕ} (s : JoinState n) (p : Candidate n) : JoinState n :=
  let u := p.1 ∪ p.2
  let joinedDistance := fun c => (s.d p.1 c + s.d p.2 c - s.d p.1 p.2) / 2
  ⟨insert u ((s.active.erase p.1).erase p.2), fun a b =>
    if a = u then if b = u then 0 else joinedDistance b
    else if b = u then joinedDistance a else s.d a b⟩

def trace {n : ℕ} (tie : TieRule n) : ℕ → JoinState n → List (Candidate n)
  | 0, _ => []
  | k + 1, state =>
    match tie.choose (minimizingPairs state) with
    | none => []
    | some pair => pair :: trace tie k (join state pair)

def njTrace {n : ℕ} (tie : TieRule n) (d : Dissimilarity n) : List (Candidate n) :=
  trace tie (n - 3) (initial d)

def njTopology {n : ℕ} (tie : TieRule n) (d : Dissimilarity n) : Finset (Cluster n) :=
  ((njTrace tie d).flatMap fun p =>
    let c := p.1 ∪ p.2
    [c, Finset.univ \ c]).toFinset

def cherryTopology (a b c d : Fin 5) : Finset (Cluster 5) :=
  let p : Cluster 5 := {a, b}
  let q : Cluster 5 := {c, d}
  {p, q, Finset.univ \ p, Finset.univ \ q}

abbrev State := Fin 4
abbrev Pattern := Fin 5 → State
abbrev Alignment (k : ℕ) := Fin k → Pattern

def empiricalCorrelation {k : ℕ} (A : Alignment k) (p : Pair 5) : ℝ :=
  1 - (4 / 3 : ℝ) * ((Finset.univ.filter
    fun t => A t p.val.1 ≠ A t p.val.2).card : ℝ) / (k : ℝ)

def Correctable {k : ℕ} (A : Alignment k) : Prop := ∀ p, 0 < empiricalCorrelation A p

def corrected {k : ℕ} (A : Alignment k) : Dissimilarity 5 :=
  fun p => -(3 / 4 : ℝ) * Real.log (empiricalCorrelation A p)

def attachment (isB : Bool) (i : Fin 5) : Fin 3 :=
  if i = 0 ∨ i = 2 then 1
  else if i = 3 ∨ (if isB then i = 1 else i = 4) then 2
  else 0

def jc (r : ℝ) (i j : State) : ℝ :=
  (if i = j then r else 0) + (1 - r) / 4

def siteMass (isB : Bool) (x : Pattern) : ℝ :=
  ∑ h : Fin 3 → State, (1 / 4 : ℝ) * jc (1 / 2) (h 0) (h 1) *
    jc (1 / 2) (h 0) (h 2) * ∏ i : Fin 5,
      jc (((2 : ℝ) ^ (24 : ℕ))⁻¹) (h (attachment isB i)) (x i)

def likelihood {k : ℕ} (isB : Bool) (A : Alignment k) : ℝ :=
  ∏ t, siteMass isB (A t)

def fullSuccess (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ A : Alignment k, max (likelihood false A) (likelihood true A)

def summarySuccess {k : ℕ} {Y : Type} [Fintype Y] (statistic : Alignment k → Y) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : Y,
    max (∑ A : Alignment k, if statistic A = y then likelihood false A else 0)
        (∑ A : Alignment k, if statistic A = y then likelihood true A else 0)

/-- The statistic may have any behavior on data with undefined corrected distances. -/
def RankBased {k : ℕ} {Y : Type} (statistic : Alignment k → Y) : Prop :=
  ∀ A B, Correctable A → Correctable B → SameRanks (corrected A) (corrected B) →
    statistic A = statistic B

end QuartetInfo
