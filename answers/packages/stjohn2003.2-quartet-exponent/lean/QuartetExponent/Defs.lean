module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Classical

noncomputable section

local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

namespace QuartetExponent

abbrev Vertex (n : ℕ) := Fin (2 * n - 2)
abbrev State := Fin 4

def SimplePath {n : ℕ} (adj : Vertex n → Vertex n → Bool)
    (u v : Vertex n) (p : List (Vertex n)) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.Nodup ∧
    p.IsChain (fun x y => adj x y = true)

/-- An unrooted connected simple graph with unique simple paths, labelled degree-one
vertices, and all other vertices of degree three. The root is for generating sites. -/
structure Tree (n : ℕ) where
  adj : Vertex n → Vertex n → Bool
  symmetric : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false
  leaf : Fin n ↪ Vertex n
  degree : ∀ u,
    (Finset.univ.filter fun v => adj u v = true).card =
      if u ∈ Finset.univ.image leaf then 1 else 3
  path : Vertex n → Vertex n → List (Vertex n)
  path_valid : ∀ u v, SimplePath adj u v (path u v)
  path_unique : ∀ u v p, SimplePath adj u v p → p = path u v
  root : Vertex n

structure JCTree (n : ℕ) extends Tree n where
  weight : Vertex n → Vertex n → ℝ
  weight_symmetric : ∀ u v, weight u v = weight v u
  weight_pos : ∀ u v, adj u v = true → 0 < weight u v

def Within {n : ℕ} (T : JCTree n) (f g : ℝ) : Prop :=
  ∀ u v, T.adj u v = true → f ≤ T.weight u v ∧ T.weight u v ≤ g

def Homogeneous {n : ℕ} (T : JCTree n) (g : ℝ) : Prop :=
  ∀ u v, T.adj u v = true → T.weight u v = g

def edgeDistance {n : ℕ} (T : Tree n) (x y : Fin n) : ℕ :=
  (T.path (T.leaf x) (T.leaf y)).length - 1

def diameter {n : ℕ} (T : Tree n) : ℕ :=
  (Finset.univ : Finset (Fin n × Fin n)).sup fun p => edgeDistance T p.1 p.2

def longPairs {n : ℕ} (T : Tree n) (j : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p =>
    p.1 < p.2 ∧ n - 1 - j ≤ edgeDistance T p.1 p.2

def metric {n : ℕ} (T : JCTree n) (x y : Fin n) : ℝ :=
  let p := T.path (T.leaf x) (T.leaf y)
  (List.zipWith T.weight p (p.drop 1)).sum

def jc (t : ℝ) (a b : State) : ℝ :=
  (if a = b then Real.exp (-(4 / 3 : ℝ) * t) else 0) +
    (1 - Real.exp (-(4 / 3 : ℝ) * t)) / 4

def fullVertexMass {n : ℕ} (T : JCTree n) (pattern : Vertex n → State) : ℝ :=
  (1 / 4 : ℝ) * ∏ u : Vertex n,
    match (T.path u T.root)[1]? with
    | none => 1
    | some v => jc (T.weight v u) (pattern v) (pattern u)

abbrev FullSite (n : ℕ) := Fin n → State
abbrev LocalSite := Fin 4 → State
abbrev FullAlignment (n k : ℕ) := Fin k → FullSite n
abbrev LocalAlignment (k : ℕ) := Fin k → LocalSite
abbrev Split := Fin 3

def fullMass {n : ℕ} (T : JCTree n) (site : FullSite n) : ℝ :=
  ∑ p : Vertex n → State,
    if ∀ i, p (T.leaf i) = site i then fullVertexMass T p else 0

/-- Increasing order provides the unique representation of each four-subset. -/
structure Quartet (n : ℕ) where
  taxa : Fin 4 ↪ Fin n
  increasing : StrictMono taxa

def localMass {n : ℕ} (T : JCTree n) (S : Quartet n) (site : LocalSite) : ℝ :=
  ∑ p : Vertex n → State,
    if ∀ i, p (T.leaf (S.taxa i)) = site i then fullVertexMass T p else 0

def restrict {n k : ℕ} (S : Quartet n) (A : FullAlignment n k) : LocalAlignment k :=
  fun t i => A t (S.taxa i)

/-- The three pair sums are indexed by 01|23, 02|13 and 03|12. -/
def pairSums (d : Fin 4 → Fin 4 → ℝ) (i : Split) : ℝ :=
  if i = 0 then d 0 1 + d 2 3
  else if i = 1 then d 0 2 + d 1 3
  else d 0 3 + d 1 2

def strictMinimum (sums : Split → ℝ) : Option Split :=
  if h : ∃ s, ∀ t, t ≠ s → sums s < sums t
  then some (Classical.choose h)
  else none

def trueCall {n : ℕ} (T : JCTree n) (S : Quartet n) : Option Split :=
  strictMinimum (pairSums fun i j => metric T (S.taxa i) (S.taxa j))

structure LocalRule (k : ℕ) where
  weight : LocalAlignment k → Option Split → ℝ
  nonneg : ∀ A s, 0 ≤ weight A s
  normalized : ∀ A, (∑ s, weight A s) = 1

def correctProbability {n k : ℕ}
    (T : JCTree n) (S : Quartet n) (rule : LocalRule k) : ℝ :=
  ∑ A : LocalAlignment k, (∏ t, localMass T S (A t)) *
    match trueCall T S with
    | none => 0
    | some s => rule.weight A (some s)

def mismatch {X : Type} {k : ℕ} (A : Fin k → X → State) (i j : X) : ℝ :=
  ((Finset.univ.filter fun t => A t i ≠ A t j).card : ℝ) / (k : ℝ)

def correlation {k : ℕ} (A : LocalAlignment k) (i j : Fin 4) : ℝ :=
  1 - (4 / 3 : ℝ) * mismatch A i j

def correctedCall {k : ℕ} (A : LocalAlignment k) : Option Split :=
  if ∀ i j, i < j → 0 < correlation A i j then
    strictMinimum (pairSums fun i j => -(3 / 4 : ℝ) * Real.log (correlation A i j))
  else none

def CompleteCorrect {n k : ℕ} (T : JCTree n) (A : FullAlignment n k)
    (complete : Quartet n → LocalAlignment k → Option Split) : Prop :=
  ∀ S, (correctedCall (restrict S A)).orElse (fun _ => complete S (restrict S A)) =
    trueCall T S

def fullSuccess {n k : ℕ} (T : JCTree n)
    (complete : Quartet n → LocalAlignment k → Option Split) : ℝ :=
  ∑ A : FullAlignment n k, if CompleteCorrect T A complete then
    ∏ t, fullMass T (A t)
  else 0

def theta (n : ℕ) (g : ℝ) : ℝ :=
  Real.exp (-(4 / 3 : ℝ) * g * ((n - 4 : ℕ) : ℝ))

def lowerSites (n : ℕ) (g delta : ℝ) : ℝ :=
  let v := theta n g
  (1 - v) / (8 * v^2) * ((1 - 2 * delta) * Real.log ((1 - delta) / delta))

def upperSites (n : ℕ) (f g delta : ℝ) : ℝ :=
  let a := (9 / 8 : ℝ) * (1 - Real.exp (-(4 / 9 : ℝ) * f))^2
  let s := Real.exp (1 - Real.exp ((8 / 3 : ℝ) * g))
  let c := 18 * (1 + s) / (1 - s)^3
  (Real.exp ((8 / 3 : ℝ) * g * ((n - 1 : ℕ) : ℝ)) / a) * Real.log (c / delta)

def trueMismatch (d : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (1 - Real.exp (-(4 / 3 : ℝ) * d))

def nearbyThreshold (g : ℝ) : ℝ :=
  (trueMismatch (3 * g) + trueMismatch (5 * g)) / 2

def nearbyGap (g : ℝ) : ℝ :=
  trueMismatch (5 * g) - trueMismatch (3 * g)

def pairSuccess {n k : ℕ} (T : JCTree n) (x y : Fin n) (g : ℝ)
    (chooseFar : Bool) : ℝ :=
  ∑ A : FullAlignment n k,
    if (nearbyThreshold g < mismatch A x y) ↔ chooseFar = true then
      ∏ t, fullMass T (A t)
    else 0

def directedKL (p q : LocalSite → ℝ) : ℝ :=
  ∑ z : LocalSite, p z * Real.log (p z / q z)

end QuartetExponent
