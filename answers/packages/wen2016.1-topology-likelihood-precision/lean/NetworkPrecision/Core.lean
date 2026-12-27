module

public import Mathlib.Tactic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
set_option autoImplicit false

open scoped BigOperators Classical
open MeasureTheory

namespace NetworkPrecision

abbrev Vertex (n : ℕ) := Fin (n + 1)
abbrev Clades (X : Type) := Finset (Finset X)

variable {n : ℕ} {X : Type}

structure BinaryNetwork (n : ℕ) (X : Type) where
  parents : Vertex n → List (Vertex n)
  distinctParents : ∀ v, (parents v).Nodup
  older : ∀ v p, p ∈ parents v → v < p
  leaf : X → Vertex n
  injectiveLeaf : Function.Injective leaf
  leafIsNonRoot : ∀ x, leaf x ≠ Fin.last n
  degree : ∀ v,
    let out := ((List.ofFn (fun i : Vertex n => i)).filter
      (fun x => (parents x).contains v)).length
    if v = Fin.last n then
      (parents v).length = 0 ∧ out = 2
    else if ∃ x, leaf x = v then
      (parents v).length = 1 ∧ out = 0
    else
      ((parents v).length = 1 ∧ out = 2) ∨ ((parents v).length = 2 ∧ out = 1)

abbrev Edge (N : BinaryNetwork n X) :=
  { vp : Vertex n × Vertex n // vp.2 ∈ N.parents vp.1 }

abbrev Reticulation (N : BinaryNetwork n X) :=
  { v : Vertex n // (N.parents v).length = 2 }

structure Lineage (X : Type) where
  leaves : Finset X
  clades : Clades X

abbrev Forest (X : Type) := List (Lineage X)
abbrev State (n : ℕ) (X : Type) := Vertex n → Forest X

def leafLineage [DecidableEq X] (x : X) : Lineage X := ⟨{x}, {{x}}⟩

def merge [DecidableEq X] (a b : Lineage X) : Lineage X :=
  let descendants := a.leaves ∪ b.leaves
  ⟨descendants, insert descendants (a.clades ∪ b.clades)⟩

def pairIndices (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i => ((List.range k).filter (fun j => decide (i < j))).map (i, ·)

noncomputable def mergeAt [DecidableEq X] (u : ℝ) (xs : Forest X) : Forest X :=
  let pairs := pairIndices xs.length
  match pairs[⌊u * (pairs.length : ℝ)⌋₊]? with
  | none => xs
  | some (i, j) =>
    match xs[i]?, xs[j]? with
    | some a, some b => merge a b :: (xs.eraseIdx j).eraseIdx i
    | _, _ => xs

/-- Each tag, ordered vertex pair and index identifies a separate uniform draw.
Tags 0, 1, and 2 represent waiting clocks, pairs, and parental routes. -/
abbrev DrawIndex (n k : ℕ) := Fin 3 × Vertex n × Vertex n × Fin (k + 1)
abbrev Noise (n k : ℕ) := DrawIndex n k → ℝ

def draw {k : ℕ} (u : Noise n k) (tag : Fin 3) (v p : Vertex n) (j : ℕ) : ℝ :=
  if hj : j < k + 1 then u (tag, v, p, ⟨j, hj⟩) else 0

/-- Backward within-edge simulation. The root above all finite edges ignores waits. -/
noncomputable def evolve [DecidableEq X] (clock pair : ℕ → ℝ) (root : Bool) :
    ℕ → ℕ → ℝ → Forest X → Forest X
  | 0, _, _, xs => xs
  | fuel + 1, j, remaining, xs =>
    if xs.length < 2 then xs else
      let totalRate := (((xs.length : ℝ) * ((xs.length : ℝ) - 1)) / 2)
      let wait := -Real.log (1 - clock j) / totalRate
      if root = true ∨ wait ≤ remaining then
        evolve clock pair root fuel (j + 1) (remaining - wait) (mergeAt (pair j) xs)
      else xs

def put [DecidableEq X] (pending : State n X) (atVertex : Vertex n)
    (xs : Forest X) : State n X :=
  Function.update pending atVertex (pending atVertex ++ xs)

noncomputable def ancestralState [Fintype X] [DecidableEq X]
    (N : BinaryNetwork n X) (length : Vertex n → Vertex n → ℝ)
    (u : Noise n (Fintype.card X)) (switched : Bool) : State n X := by
  classical
  let capacity := Fintype.card X
  let propagate := fun (v p : Vertex n) (xs : Forest X) =>
    evolve (draw u 0 v p) (if switched then fun _ => 0 else draw u 1 v p)
      switched capacity 0 (length v p) xs
  let leaves := fun v => (Finset.univ.filter (fun x => N.leaf x = v)).toList.map leafLineage
  let update := fun (pending : State n X) (v : Vertex n) =>
    let arriving := pending v ++ leaves v
    match N.parents v with
    | [p] => put pending p (propagate v p arriving)
    | [p, q] =>
      let groups := (arriving.zipIdx 0).partition fun item : Lineage X × Nat =>
        decide (draw u 2 v v (if switched then 0 else item.2) < 1 / 2)
      let left := propagate v p (groups.1.map Prod.fst)
      let right := propagate v q (groups.2.map Prod.fst)
      put (put pending p left) q right
    | _ => Function.update pending v arriving
  exact (List.ofFn fun i : Vertex n => i).foldl update fun _ => []

noncomputable def emittedTree [Fintype X] [DecidableEq X]
    (N : BinaryNetwork n X) (length : Vertex n → Vertex n → ℝ)
    (u : Noise n (Fintype.card X)) (switched : Bool) : Clades X :=
  let root := Fin.last n
  let pending := ancestralState N length u switched
  let pair := if switched then fun _ => 0 else draw u 1 root root
  let final := evolve (fun _ => 0) pair true (Fintype.card X) 0 0 (pending root)
  final.foldl (fun seen branch => seen ∪ branch.clades) ∅

noncomputable def noiseLaw (n k : ℕ) : Measure (Noise n k) :=
  Measure.pi fun _ : DrawIndex n k => volume.restrict (Set.Ico (0 : ℝ) 1)

noncomputable def topologyMass [Fintype X] [DecidableEq X]
    (N : BinaryNetwork n X) (length : Vertex n → Vertex n → ℝ) (g : Clades X) : ℝ :=
  ((noiseLaw n (Fintype.card X)) {u | emittedTree N length u false = g}).toReal

noncomputable def switchTree [Fintype X] [DecidableEq X]
    (N : BinaryNetwork n X) (bits : Reticulation N → Bool) : Clades X := by
  classical
  refine emittedTree N (fun _ _ => 0) (fun (tag, v, _, _) => ?_) true
  exact if tag = 2 then
    if hv : (N.parents v).length = 2 then
      if bits ⟨v, hv⟩ then 0 else 3 / 4
    else 0
  else 0

noncomputable def switchCount [Fintype X] [DecidableEq X]
    (N : BinaryNetwork n X) (g : Clades X) : ℕ := by
  classical
  exact (Finset.univ.filter (fun bits : Reticulation N → Bool => switchTree N bits = g)).card

noncomputable def switchMass [Fintype X] [DecidableEq X]
    (N : BinaryNetwork n X) (g : Clades X) : ℝ :=
  switchCount N g / (2 : ℝ) ^ (Fintype.card (Reticulation N))

noncomputable def switchTV [Fintype X] [DecidableEq X]
    (N : BinaryNetwork n X) (length : Vertex n → Vertex n → ℝ) : ℝ := by
  classical
  exact 1 - ∑ g : Clades X, min (topologyMass N length g) (switchMass N g)

noncomputable def gapLength (N : BinaryNetwork n X) : ℕ :=
  Fintype.card (Reticulation N) + Fintype.card (Edge N) + 3

noncomputable def vertexAge (N : BinaryNetwork n X) (v : Vertex n) : ℕ := by
  classical
  exact if ∃ x, N.leaf x = v then 0 else (v.val + 1) * gapLength N

noncomputable def integerLength (N : BinaryNetwork n X) (v p : Vertex n) : ℝ :=
  (vertexAge N p : ℝ) - (vertexAge N v : ℝ)

noncomputable def switchUnit (N : BinaryNetwork n X) : ℝ :=
  1 / (2 : ℝ) ^ (Fintype.card (Reticulation N))

noncomputable def scoreMean [Fintype X] [DecidableEq X] (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (f : Clades X → ℝ) : ℝ := by
  classical
  exact ∑ g, topologyMass N length g * f g

noncomputable def failureMass [Fintype X] [DecidableEq X] (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (f : Clades X → ℝ)
    (samples : ℕ) (tolerance : ℝ) (relative : Bool) : ℝ := by
  let mean := scoreMean N length f
  let allowed := if relative then mean * tolerance else tolerance
  let experiment : Measure (Fin samples → Noise n (Fintype.card X)) :=
    Measure.pi fun _ : Fin samples => noiseLaw n (Fintype.card X)
  exact (experiment {draws |
    |(∑ j : Fin samples, f (emittedTree N length (draws j) false)) /
      (samples : ℝ) - mean| > allowed}).toReal

end NetworkPrecision
