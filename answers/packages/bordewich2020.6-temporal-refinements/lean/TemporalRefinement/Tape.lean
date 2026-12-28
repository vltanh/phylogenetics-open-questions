module

public import TemporalRefinement.Algorithm

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

/-- Self-delimiting binary natural number. -/
def encNat (n : ℕ) : List Bool :=
  let ds := Nat.toDigits 2 n
  List.replicate ds.length true ++ [false] ++ ds.map (· == '1')
def encV : V → List Bool
  | .inl n => false :: encNat n
  | .inr n => true :: encNat n
def encList {α : Type} (f : α → List Bool) (xs : List α) : List Bool :=
  encNat xs.length ++ xs.flatMap f
def vKey : V → ℕ
  | .inl x => 2*x
  | .inr x => 2*x+1
def vList (U : Finset V) : List V := U.toList.mergeSort (fun v w => decide (vKey v ≤ vKey w))
def aList (A : Finset Arc) : List Arc := A.toList.mergeSort fun u v =>
  decide (Nat.pair (vKey u.1) (vKey u.2) ≤ Nat.pair (vKey v.1) (vKey v.2))

def encNums (xs : Finset ℕ) : List Bool := encList encNat (xs.toList.mergeSort (· ≤ ·))
def orderBits (xs : List (List Bool)) := xs.mergeSort fun a b =>
  decide (Encodable.encode a ≤ Encodable.encode b)
def encode (P : Profile) (k : ℕ) : List Bool :=
  encNat k ++ encNums P.taxa ++ encList id (orderBits (P.rows.toList.map fun t =>
    encList id (orderBits (t.toList.map encNums))))

inductive Action where
  | halt (answer : Bool)
  | step (next : ℕ) (symbol : Option Bool) (right : Bool)
structure Machine where
  states : ℕ
  run : ℕ → Option Bool → Action

def FiniteControl (M : Machine) : Prop :=
  0 < M.states ∧ ∀ q < M.states, ∀ s q' b d, M.run q s = .step q' b d → q' < M.states

def readOutput : List (Option Bool) → List Bool
  | [] => []
  | none :: _ => []
  | some b :: rest => b :: readOutput rest

def simulate (M : Machine) : ℕ → ℕ → List (Option Bool) → Option Bool → List (Option Bool) → Option (Bool × List Bool)
  | 0, _, _, _, _ => none
  | fuel+1, q, L, x, R =>
    match M.run q x with
    | .halt ans => some (ans,readOutput (x::R))
    | .step q' b true => simulate M fuel q' (b::L) (R.head?.join) (R.drop 1)
    | .step q' b false => simulate M fuel q' (L.drop 1) (L.head?.join) (b::R)

def encodeNet (N : Graph) : List Bool :=
  encV N.root ++ encList encV (vList N.vertices) ++ encList (fun e => encV e.1 ++ encV e.2) (aList N.arcs)

def FindsIn (binary : Bool) (M : Machine) (P : Profile) (k time : ℕ) : Prop :=
  let bits := (encode P k).map some
  ∃ ans out, simulate M time 0 [] bits.head?.join (bits.drop 1) = some (ans,out) ∧
    (ans = true ↔ Feasible binary P k) ∧ (ans = true →
      ∃ N, valid binary N P.taxa ∧ (∀ t ∈ P.rows, Displays N P.taxa t) ∧ rank N ≤ k ∧
        (∀ r, Feasible binary P r → rank N ≤ r) ∧ out = encodeNet N)

def FPTBuild (binary : Bool) (parameter : Profile → ℕ → ℕ) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℕ) (c : ℕ), FiniteControl M ∧ Computable f ∧
  ∀ P k, good P → FindsIn binary M P k (f (parameter P k) * ((encode P k).length+1)^c)


def FPTOn (binary : Bool) (eligible : Profile → ℕ → Prop) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℕ) (c : ℕ), FiniteControl M ∧ Computable f ∧
  ∀ P k, good P → eligible P k → FindsIn binary M P k (f k * ((encode P k).length+1)^c)


def resources (m : Bool) (P : Profile) (k : ℕ) : ℕ :=
  (workload m P k + 1) * (trialBound k + 1) * ((encode P k).length + 1)

def Implements (m : Bool) (M : Machine) (P : Profile) (k time : ℕ) : Prop :=
  let bits := (encode P k).map some
  ∃ ans out, simulate M time 0 [] bits.head?.join (bits.drop 1) = some (ans,out) ∧
    (ans = true ↔ ∃ s, optimal m P k s) ∧
    (ans = true → ∃ s G, optimal m P k s ∧ Written m P.taxa s G ∧ out = encodeNet G)

def Compiles (m : Bool) : Prop :=
  ∃ (M : Machine) (c : ℕ), FiniteControl M ∧
    ∀ P k, good P → Implements m M P k (resources m P k ^ c)

def factor (c k : ℕ) := ((workBound k + 1) * (trialBound k + 1)) ^ c

namespace TapeTargets

def binary_oracle (m : Bool) : Prop := FPTOn m (fun P _ => allBinary P)

def fpt_resolutions (m : Bool) : Prop := FPTBuild m (fun P k => k + resolutionBound P)

def fpt_depth (m : Bool) : Prop := FPTBuild m (fun P k => k + maxDegree P + maxDepth P)

end TapeTargets

end TemporalRefinement
