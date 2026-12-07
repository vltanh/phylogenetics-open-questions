module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace TerminalGapTilt

noncomputable section

inductive Move
  | matchBoth
  | firstOnly
  | secondOnly
  deriving DecidableEq, Fintype

abbrev Word := List Move

def Move.first : Move → Nat
  | .secondOnly => 0
  | _ => 1

def Move.second : Move → Nat
  | .firstOnly => 0
  | _ => 1

def Move.transpose : Move → Move
  | .matchBoth => .matchBoth
  | .firstOnly => .secondOnly
  | .secondOnly => .firstOnly

def endpoints (w : Word) : Nat × Nat :=
  ((w.map Move.first).sum, (w.map Move.second).sum)

def runCount (previous : Option Move) : Word → Nat
  | [] => 0
  | x :: xs => (if x ≠ .matchBoth ∧ previous ≠ some x then 1 else 0) +
      runCount (some x) xs

def leading (w : Word) : Word :=
  w.takeWhile (fun x => x != .matchBoth)

def terminalRuns (w : Word) : Nat :=
  if .matchBoth ∈ w then runCount none (leading w) + runCount none (leading w.reverse)
  else runCount none w

structure HMM (S : Type) where
  emit : S → Move
  initial : S → ℝ
  step : S → S → ℝ
  final : S → ℝ
  empty : ℝ

def suffixWeight {S : Type} (H : HMM S) : S → List S → ℝ
  | i, [] => H.final i
  | i, j :: path => H.step i j * suffixWeight H j path

def pathWeight {S : Type} (H : HMM S) : List S → ℝ
  | [] => H.empty
  | i :: path => H.initial i * suffixWeight H i path

def wordWeight {S : Type} [Fintype S] (H : HMM S) (w : Word) : ℝ :=
  ∑ path : Fin w.length → S,
    if (List.ofFn path).map H.emit = w then pathWeight H (List.ofFn path) else 0

def validHMM {S : Type} [Fintype S] (H : HMM S) : Prop :=
  0 ≤ H.empty ∧ (∀ i, 0 ≤ H.initial i ∧ 0 ≤ H.final i) ∧
    (∀ i j, 0 ≤ H.step i j) ∧ H.empty + (∑ i, H.initial i) = 1 ∧
    ∀ i, H.final i + (∑ j, H.step i j) = 1

def tiltWeight {S : Type} [Fintype S] (H : HMM S) (eta : ℝ) (w : Word) : ℝ :=
  wordWeight H w * eta ^ terminalRuns w

def totalAt {S : Type} [Fintype S] (H : HMM S) (eta : ℝ) (n : Nat) : ℝ :=
  ∑ word : Fin n → Move, tiltWeight H eta (List.ofFn word)

def normalizer {S : Type} [Fintype S] (H : HMM S) (eta : ℝ) : ℝ :=
  ∑' n : Nat, totalAt H eta n

def proper {S : Type} [Fintype S] (H : HMM S) : Prop :=
  validHMM H ∧ Summable (totalAt H 1) ∧ normalizer H 1 = 1

def geometricTail {S : Type} [Fintype S] (H : HMM S) (C rho : ℝ) : Prop :=
  ∀ k : Nat, (∑' n : Nat, if k ≤ n then totalAt H 1 n else 0) ≤ C * rho ^ k

def symmetric {S : Type} [Fintype S] (H : HMM S) : Prop :=
  ∀ w : Word, wordWeight H (w.map Move.transpose) = wordWeight H w

inductive Phase
  | leading
  | middle
  | trailing
  deriving DecidableEq, Fintype

def canStart (move : Move) (phase : Phase) : Prop :=
  if move = .matchBoth then phase = .middle ∨ phase = .trailing
  else phase = .leading

def canFollow (before after : Phase) (move : Move) : Prop :=
  match before with
  | .leading => canStart move after
  | .middle => after = .middle ∨ (move = .matchBoth ∧ after = .trailing)
  | .trailing => after = .trailing ∧ move ≠ .matchBoth

/-- The phase transitions of a decorated path, including the condition for stopping. -/
def AcceptingSuffix : Phase → List (Move × Phase) → Prop
  | p, [] => p ≠ .middle
  | p, (x, q) :: rest => canFollow p q x ∧ AcceptingSuffix q rest

/-- Assign each match its phase according to whether it is the last match. -/
def assignPhases : Phase → Word → List (Move × Phase)
  | _, [] => []
  | p, x :: rest =>
    let q := if x = .matchBoth then
      if Move.matchBoth ∈ rest then Phase.middle else Phase.trailing
      else p
    (x, q) :: assignPhases q rest

def factor (eta : ℝ) (phase : Phase) (old : Option Move) (new : Move) : ℝ :=
  if phase ≠ .middle ∧ new ≠ .matchBoth ∧ some new ≠ old then eta else 1

def decorated {S : Type} (H : HMM S) (eta : ℝ) : HMM (S × Phase) := by
  classical
  exact {
    emit := fun x => H.emit x.1
    initial := fun x =>
      if canStart (H.emit x.1) x.2 then H.initial x.1 * factor eta x.2 none (H.emit x.1)
      else 0
    step := fun x y =>
      if canFollow x.2 y.2 (H.emit y.1) then
        H.step x.1 y.1 * factor eta y.2 (some (H.emit x.1)) (H.emit y.1)
      else 0
    final := fun x => if x.2 = .middle then 0 else H.final x.1
    empty := H.empty
  }

def productive {S : Type} (H : HMM S) (i : S) : Prop :=
  ∃ path : List S, i ∈ path ∧ 0 < pathWeight H path

def trim {S : Type} (H : HMM S) : HMM S := by
  classical
  exact {
    emit := H.emit
    initial := fun i => if productive H i then H.initial i else 0
    step := fun i j => if productive H i ∧ productive H j then H.step i j else 0
    final := fun i => if productive H i then H.final i else 0
    empty := H.empty
  }

def endpointMass {S : Type} [Fintype S] (H : HMM S) (eta : ℝ) (n m : Nat) : ℝ :=
  ∑ l ∈ Finset.range (n + m + 1),
    ∑ f : Fin l → Move,
      if endpoints (List.ofFn f) = (n, m) then tiltWeight H eta (List.ofFn f) else 0

def endpointWeightedMoment {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (n m power : Nat) : ℝ :=
  ∑ l ∈ Finset.range (n + m + 1),
    ∑ f : Fin l → Move,
      if endpoints (List.ofFn f) = (n, m) then
        tiltWeight H eta (List.ofFn f) * (terminalRuns (List.ofFn f) : ℝ) ^ power else 0

def endpointMoment {S : Type} [Fintype S] (H : HMM S) (eta : ℝ)
    (n m power : Nat) : ℝ :=
  endpointWeightedMoment H eta n m power / endpointMass H eta n m

def forwardFuel {S : Type} [Fintype S] (H : HMM S) : Nat → Nat → Nat → S → ℝ
  | 0, _, _, _ => 0
  | fuel + 1, n, m, j =>
    let a := (H.emit j).first
    let b := (H.emit j).second
    if a ≤ n ∧ b ≤ m then
      (if a = n ∧ b = m then H.initial j else 0) +
        ∑ i, forwardFuel H fuel (n - a) (m - b) i * H.step i j
    else 0

def endpointDP {S : Type} [Fintype S] (H : HMM S) (n m : Nat) : ℝ :=
  (if n = 0 ∧ m = 0 then H.empty else 0) +
    ∑ j, forwardFuel H (n + m) n m j * H.final j

def normalizedWord {S : Type} [Fintype S] (H : HMM S) (eta : ℝ) (w : Word) : ℝ :=
  tiltWeight H eta w / normalizer H eta

def endpointMarginal {S : Type} [Fintype S] (H : HMM S) (eta : ℝ) (n : Nat) : ℝ :=
  (∑' m : Nat, endpointMass H eta n m) / normalizer H eta

def coefficientEquations {S : Type} [Fintype S] (H : HMM S) (f : Nat → S → ℝ) : Prop :=
  ∀ n i, f n i =
    (if n = 0 then H.final i else 0) +
    ∑ j, if (H.emit j).first = 0 then H.step i j * f n j
      else if 0 < n then H.step i j * f (n - 1) j else 0

structure RootedTree (V : Type) where
  root : V
  parent : V → Option V
  depth : V → Nat
  rootHasNoParent : parent root = none
  parentExists : ∀ v, v ≠ root → ∃ p, parent v = some p ∧ depth p < depth v

def adjacent {V : Type} (T : RootedTree V) (v w : V) : Prop :=
  T.parent v = some w ∨ T.parent w = some v

def consistent {V : Type} (T : RootedTree V) (lengths : V → Nat)
    (edges : V → Word) : Prop :=
  edges T.root = [] ∧ ∀ v p, T.parent v = some p → endpoints (edges v) = (lengths p, lengths v)

def rootedMass {V S : Type} [Fintype V] [Fintype S]
    (T : RootedTree V) (H : HMM S) (eta : ℝ) (lengths : V → Nat) (edges : V → Word) : ℝ := by
  classical
  exact if consistent T lengths edges ∧ (∀ v, 0 < endpointMarginal H eta (lengths v)) then
    endpointMarginal H eta (lengths T.root) *
      (∏ v, match T.parent v with
        | none => 1
        | some p => normalizedWord H eta (edges v) / endpointMarginal H eta (lengths p))
  else 0

def orientWords {V : Type} (T : RootedTree V) (A : V → V → Word) : V → Word :=
  fun v => match T.parent v with | none => [] | some p => A p v

end

end TerminalGapTilt
