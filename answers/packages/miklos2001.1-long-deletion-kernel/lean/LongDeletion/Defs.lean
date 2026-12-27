module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Filter

namespace LongDeletion

structure Rates where
  birth : ℝ
  stop : ℝ
  deletion : ℕ → ℝ
  totalDeletion : ℝ
  birth_pos : 0 < birth
  stop_pos : 0 < stop
  stop_lt_one : stop < 1
  deletion_nonneg : ∀ d, 0 ≤ deletion d
  deletion_hasSum : HasSum (fun j => deletion (j + 1)) totalDeletion

def geometricBirth (rates : Rates) (extra : ℕ) : ℝ :=
  rates.birth * rates.stop * (1 - rates.stop) ^ extra

def leaveRate (rates : Rates) (length : ℕ) : ℝ :=
  rates.birth * (length + 1) + rates.totalDeletion * length

def insertBlock {α : Type*} (marker : α) (word : List α)
    (start size : ℕ) : List α :=
  word.take start ++ List.replicate size marker ++ word.drop start

def deleteBlock {α : Type*} (word : List α) (start size : ℕ) : List α :=
  word.take start ++ word.drop (start + size)

def wordsOfLength (α : Type*) [Fintype α] [DecidableEq α] :
    ℕ → Finset (List α)
  | 0 => {[]}
  | length + 1 =>
      (Finset.univ : Finset α).biUnion
        (fun marker => (wordsOfLength α length).image (List.cons marker))

def wordsUpTo (α : Type*) [Fintype α] [DecidableEq α] (cutoff : ℕ) :
    Finset (List α) :=
  (Finset.range (cutoff + 1)).biUnion (wordsOfLength α)

abbrev State (α : Type*) [Fintype α] [DecidableEq α] (cutoff : ℕ) :=
  ↥(wordsUpTo α cutoff)

def deletionEventRate (rates : Rates) (terminal : Bool) (suffix extra : ℕ) : ℝ :=
  if terminal && (extra + 1 == suffix) then
    rates.totalDeletion - ∑ d ∈ Finset.range extra, rates.deletion (d + 1)
  else rates.deletion (extra + 1)

noncomputable def jumpRate {α : Type*} [DecidableEq α] (rates : Rates)
    (terminal : Bool) (marker : α) (cutoff : ℕ) (fromWord toWord : List α) : ℝ :=
  (∑ start ∈ Finset.range (fromWord.length + 1),
    ∑ extra ∈ Finset.range (cutoff - fromWord.length),
      if insertBlock marker fromWord start (extra + 1) = toWord then
        geometricBirth rates extra else 0) +
  (∑ start ∈ Finset.range fromWord.length,
    ∑ extra ∈ Finset.range (fromWord.length - start),
      if deleteBlock fromWord start (extra + 1) = toWord then
        deletionEventRate rates terminal (fromWord.length - start) extra else 0)

noncomputable def killedGenerator {α : Type*} [Fintype α] [DecidableEq α]
    (rates : Rates) (terminal : Bool) (marker : α) (cutoff : ℕ) :
    Matrix (State α cutoff) (State α cutoff) ℝ :=
  fun fromState toState =>
    if fromState = toState then -leaveRate rates fromState.val.length
    else jumpRate rates terminal marker cutoff fromState.val toState.val

noncomputable def uniformStep {α : Type*} [Fintype α] [DecidableEq α]
    (rates : Rates) (terminal : Bool) (marker : α) (cutoff : ℕ) :
    Matrix (State α cutoff) (State α cutoff) ℝ :=
  1 + (leaveRate rates cutoff)⁻¹ • killedGenerator rates terminal marker cutoff

noncomputable def poissonWeight (mean : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-mean) * mean ^ j / j.factorial

noncomputable def finiteTerm {α : Type*} [Fintype α] [DecidableEq α]
    (rates : Rates) (terminal : Bool) (marker : α) (cutoff : ℕ) (time : ℝ)
    (fromWord toWord : List α) (j : ℕ) : ℝ := by
  classical
  exact if hFrom : fromWord ∈ wordsUpTo α cutoff then
      if hTo : toWord ∈ wordsUpTo α cutoff then
        poissonWeight (time * leaveRate rates cutoff) j *
          ((uniformStep rates terminal marker cutoff) ^ j) ⟨fromWord, hFrom⟩ ⟨toWord, hTo⟩
      else 0
    else 0

noncomputable def finiteKernel {α : Type*} [Fintype α] [DecidableEq α]
    (rates : Rates) (terminal : Bool) (marker : α) (cutoff : ℕ) (time : ℝ)
    (fromWord toWord : List α) : ℝ :=
  ∑' j, finiteTerm rates terminal marker cutoff time fromWord toWord j

noncomputable def gap (rates : Rates) (terminal : Bool) (cutoff : ℕ)
    (time : ℝ) (initial final : ℕ) : ℝ :=
  finiteKernel rates terminal false cutoff time
    (List.replicate initial true) (List.replicate final false)

abbrev Marks (n : ℕ) := List (Option (Fin n))

def initialMarks (n : ℕ) : Marks n :=
  List.ofFn (fun index : Fin n => some index)

noncomputable def fullFinite (rates : Rates) (n cutoff : ℕ)
    (time : ℝ) (word : Marks n) : ℝ :=
  finiteKernel rates true none cutoff time (initialMarks n) word

noncomputable def fullKernel (rates : Rates) (n : ℕ)
    (time : ℝ) (word : Marks n) : ℝ :=
  ⨆ cutoff : ℕ, fullFinite rates n cutoff time word

def matchedPairs {n : ℕ} (word : Marks n) : List (ℕ × ℕ) :=
  word.zipIdx.filterMap (fun (mark, dst) => mark.map (fun src => (src.val + 1, dst + 1)))

def ordered {n : ℕ} (word : Marks n) : Prop :=
  (matchedPairs word).Pairwise (fun a b => a.1 < b.1)

def gapSizes {n : ℕ} (word : Marks n) : List (ℕ × ℕ) :=
  let points := (0, 0) :: (matchedPairs word ++ [(n + 1, word.length + 1)])
  (points.zip points.tail).map (fun (a, b) => (b.1 - a.1 - 1, b.2 - a.2 - 1))

noncomputable def gapProduct (rates : Rates) (cutoff : ℕ) (time : ℝ) :
    List (ℕ × ℕ) → ℝ
  | [] => 1
  | [(p, q)] => gap rates true cutoff time p q
  | (p, q) :: next :: rest =>
      gap rates false cutoff time p q * gapProduct rates cutoff time (next :: rest)

noncomputable def factoredFinite (rates : Rates) (n cutoff : ℕ)
    (time : ℝ) (word : Marks n) : ℝ :=
  Real.exp (-((matchedPairs word).length : ℝ) * rates.totalDeletion * time) *
    gapProduct rates cutoff time (gapSizes word)

noncomputable def exitBound (rates : Rates) (n cutoff : ℕ) (time h : ℝ) : ℝ :=
  let c := rates.birth * h / (1 - (1 - rates.stop) * h)
  let z := 1 + (h - 1) * Real.exp (-c * time)
  min 1 (h ^ (n + 1) / z ^ (cutoff + 2))

noncomputable def crossMass (rates : Rates) (n cutoff : ℕ) (time : ℝ) : ℝ :=
  1 - ∑ word ∈ wordsUpTo (Option (Fin n)) cutoff, fullFinite rates n cutoff time word

noncomputable def substitutionTransition {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℝ) (time : ℝ) : Matrix α α ℝ :=
  ∑' j : ℕ, (time ^ j / j.factorial) • Q ^ j

structure ResidueLaw (α : Type*) [Fintype α] where
  equilibrium : α → ℝ
  Q : Matrix α α ℝ
  equilibrium_nonneg : ∀ a, 0 ≤ equilibrium a
  equilibrium_sum : ∑ a, equilibrium a = 1
  rate_nonneg : ∀ a b, a ≠ b → 0 ≤ Q a b
  rate_rowSum : ∀ a, ∑ b, Q a b = 0
  equilibrium_stationary : ∀ b, ∑ a, equilibrium a * Q a b = 0

noncomputable def letterWeight {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (law : ResidueLaw α) (time : ℝ) (parent : Fin n → α)
    (observed : List α) (word : Marks n) : ℝ :=
  ((word.zip observed).map (fun (mark, value) =>
    match mark with
    | none => law.equilibrium value
    | some a => substitutionTransition law.Q time (parent a) value)).prod

noncomputable def rawLikelihood {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (rates : Rates) (law : ResidueLaw α) (time : ℝ)
    (parent : Fin n → α) (observed : List α) : ℝ := by
  classical
  exact ∑ word ∈ (wordsOfLength (Option (Fin n)) observed.length).filter ordered,
    fullKernel rates n time word * letterWeight law time parent observed word

noncomputable def rawFinite {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (rates : Rates) (law : ResidueLaw α) (cutoff : ℕ) (time : ℝ)
    (parent : Fin n → α) (observed : List α) : ℝ := by
  classical
  exact ∑ word ∈ (wordsOfLength (Option (Fin n)) observed.length).filter ordered,
    factoredFinite rates n cutoff time word * letterWeight law time parent observed word

end LongDeletion
