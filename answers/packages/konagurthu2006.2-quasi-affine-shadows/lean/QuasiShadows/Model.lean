import Mathlib

namespace QuasiShadows

open scoped BigOperators

abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Coordinate (n : ℕ) := Fin n → ℕ
abbrev State (n : ℕ) := Coordinate n × Mask n
abbrev Cost := WithTop ℤ
abbrev Path (n : ℕ) := List (Mask n)

def minusCredit (c : Cost) (w : ℤ) : Cost :=
  c + ((-w : ℤ) : Cost)

def credit {n : ℕ} (g : Fin n → Fin n → ℕ) (A B : Mask n) : ℤ :=
  ∑ i ∈ A, ∑ j ∈ B, (g i j : ℤ)

def complement {n : ℕ} (p : Mask n) : Mask n := Finset.univ \ p

def agreementCredit {n : ℕ} (g : Fin n → Fin n → ℕ) (p q : Mask n) : ℤ :=
  credit g (p ∩ q) (complement p ∩ complement q)

noncomputable def restrictionMin {n : ℕ} (V : Mask n → Cost) (A B : Mask n) : Cost := by
  classical
  exact (Finset.univ.filter fun p => A ⊆ p ∧ Disjoint p B).inf V

noncomputable def downwardMin {n : ℕ} (J : Mask n → Mask n → Cost)
    (A B : Mask n) : Cost :=
  (A.powerset.product B.powerset).inf fun AB => J AB.1 AB.2

noncomputable def transformed {n : ℕ} (g : Fin n → Fin n → ℕ)
    (V : Mask n → Cost) (q : Mask n) : Cost :=
  downwardMin (fun A B => minusCredit (restrictionMin V A B) (credit g A B))
    q (complement q)

structure Instance (n : ℕ) where
  length : Coordinate n
  opening : Fin n → Fin n → ℕ
  extension : Fin n → Fin n → ℤ
  substitution : Fin n → Fin n → ℕ → ℕ → ℤ

def freshCost {n : ℕ} (I : Instance n) (x : Coordinate n) (q : Mask n) : ℤ :=
  (∑ i ∈ q, ∑ j ∈ complement q, (I.extension i j + (I.opening i j : ℤ))) +
    (∑ i ∈ q, ∑ j ∈ q.filter (fun j => i < j), I.substitution i j (x i) (x j))

def edgeCost {n : ℕ} (I : Instance n) (s : State n) (q : Mask n) : ℤ :=
  freshCost I s.1 q - agreementCredit I.opening s.2 q

def advance {n : ℕ} (s : State n) (q : Mask n) : State n :=
  (fun i => s.1 i + if i ∈ q then 1 else 0, q)

def start {n : ℕ} : State n := (fun _ => 0, ∅)

def legalStep {n : ℕ} (I : Instance n) (resets : Bool) (s : State n) (q : Mask n) :
    Prop :=
  (q.Nonempty ∨ (resets = true ∧ s.2.Nonempty)) ∧
    ∀ i, (advance s q).1 i ≤ I.length i

def legalFrom {n : ℕ} (I : Instance n) (resets : Bool) (s : State n) :
    Path n → Prop
  | [] => True
  | q :: qs => legalStep I resets s q ∧ legalFrom I resets (advance s q) qs

def vertices {n : ℕ} (s : State n) : Path n → List (State n)
  | [] => [s]
  | q :: qs => s :: vertices (advance s q) qs

def endpoint {n : ℕ} (s : State n) (P : Path n) : State n :=
  P.foldl advance s

def pathCost {n : ℕ} (I : Instance n) (s : State n) : Path n → ℤ
  | [] => 0
  | q :: qs => edgeCost I s q + pathCost I (advance s q) qs

def project {n : ℕ} (S : Mask n) (P : Path n) : Path n :=
  P.map (fun q => q ∩ S)

def restrict {n : ℕ} (I : Instance n) (S : Mask n) : Instance n where
  length i := if i ∈ S then I.length i else 0
  opening i j := if i ∈ S ∧ j ∈ S then I.opening i j else 0
  extension i j := if i ∈ S ∧ j ∈ S then I.extension i j else 0
  substitution i j a b := if i ∈ S ∧ j ∈ S then I.substitution i j a b else 0

def complete {n : ℕ} (I : Instance n) (resets : Bool) (s : State n) (P : Path n) :
    Prop :=
  legalFrom I resets s P ∧ (endpoint s P).1 = I.length

def inside {n : ℕ} (A : Set (State n)) (s : State n) (P : Path n) : Prop :=
  ∀ v ∈ vertices s P, v ∈ A

def words {n : ℕ} : ℕ → Finset (Path n)
  | 0 => {[]}
  | k + 1 => insert [] (Finset.univ.biUnion fun q : Mask n =>
      (words k).image (List.cons q))

def pathLimit {n : ℕ} (I : Instance n) : ℕ := 2 * (∑ i, I.length i) + 1

noncomputable def optimum {n : ℕ} (I : Instance n) (resets : Bool)
    (A : Set (State n)) : Cost := by
  classical
  exact ((words (pathLimit I)).filter fun P => complete I resets start P ∧
    inside A start P).inf (fun P => (pathCost I start P : Cost))

noncomputable def forward {n : ℕ} (I : Instance n) (resets : Bool)
    (A : Set (State n)) (target : State n) : Cost := by
  classical
  exact ((words (pathLimit I)).filter fun P => legalFrom I resets start P ∧
    endpoint start P = target ∧ inside A start P).inf (fun P => (pathCost I start P : Cost))

noncomputable def backward {n : ℕ} (I : Instance n) (resets : Bool)
    (A : Set (State n)) (source : State n) : Cost := by
  classical
  exact ((words (pathLimit I)).filter fun P => complete I resets source P ∧
    inside A source P).inf (fun P => (pathCost I source P : Cost))

noncomputable def through {n : ℕ} (I : Instance n) (resets : Bool)
    (A : Set (State n)) (state : State n) : Cost := by
  classical
  exact ((words (pathLimit I)).filter fun P => complete I resets start P ∧
    inside A start P ∧ state ∈ vertices start P).inf (fun P => (pathCost I start P : Cost))

def restrictState {n : ℕ} (s : State n) (S : Mask n) : State n :=
  (fun i => if i ∈ S then s.1 i else 0, s.2 ∩ S)

def candidate {n : ℕ} (Y : Mask n → Set (State n)) (S : Mask n) : Set (State n) :=
  {s | ∀ R : Mask n, R ⊆ S → 2 ≤ R.card → R.card + 1 = S.card →
    restrictState s R ∈ Y R}

noncomputable def standalone {n : ℕ} (I : Instance n) (S : Mask n) : Cost :=
  optimum (restrict I S) false Set.univ

noncomputable def slack {n : ℕ} (I : Instance n) (H : Path n) (k : ℕ) : ℤ :=
  ∑ R ∈ Finset.univ.filter (fun R : Mask n => R.card = k),
    (pathCost (restrict I R) start (project R H) - (standalone I R).untopD 0)

noncomputable def restrictedSlack {n : ℕ} (I : Instance n) (H : Path n)
    (Y : Mask n → Set (State n)) (k : ℕ) : ℤ :=
  ∑ R ∈ Finset.univ.filter (fun R : Mask n => R.card = k),
    (pathCost (restrict I R) start (project R H) -
      (optimum (restrict I R) true (candidate Y R)).untopD 0)

def calculatedShadows {n : ℕ} (I : Instance n) (H : Path n)
    (Y : Mask n → Set (State n)) : Prop :=
  ∀ S : Mask n, 2 ≤ S.card → Y S =
    {s | through (restrict I S) true (candidate Y S) s ≤
      optimum (restrict I S) true (candidate Y S) + (restrictedSlack I H Y S.card : Cost)}

end QuasiShadows
