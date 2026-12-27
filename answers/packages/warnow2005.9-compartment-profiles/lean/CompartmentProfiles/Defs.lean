module
public import Mathlib

@[expose] public noncomputable section

namespace CompartmentProfiles

def finiteMinimum {A R : Type} [Fintype A] [Nonempty A] [LinearOrder R]
    (f : A → R) : R :=
  Finset.univ.inf' Finset.univ_nonempty f

def metricMessage {A : Type} [Fintype A] [Nonempty A] [MetricSpace A]
    (rootCost : A → ℝ) (p : A) : ℝ :=
  finiteMinimum (fun r => rootCost r + dist p r)

def rootSet {A R : Type} [Fintype A] [Nonempty A] [LinearOrder R]
    (f : A → R) : Finset A := by
  classical
  exact Finset.univ.filter (fun r => f r = finiteMinimum f)

def setDistance {A : Type} [MetricSpace A] (S : Finset A) (h : S.Nonempty) (p : A) : ℝ :=
  S.inf' h (dist p)

def unitChange {A : Type} [DecidableEq A] (left right : A) : ℕ :=
  if left = right then 0 else 1

def editSum {A J : Type} [Fintype J] [MetricSpace A] (x y : J → A) : ℝ :=
  ∑ j, dist (x j) (y j)

def addSites {A J : Type} [Fintype J] (table : J → A → ℝ) (x : J → A) : ℝ :=
  ∑ j, table j (x j)

def scenario {A J T : Type} [Fintype T] [Nonempty T] [Fintype J]
    (table : T → J → A → ℝ) (x : J → A) : ℝ :=
  finiteMinimum (fun t => addSites (table t) x)

def unitProfile {A J : Type} [DecidableEq A] [Fintype J]
    (offset : ℕ) (roots : J → Finset A) (x : J → A) : ℕ :=
  offset + ∑ j, if x j ∈ roots j then 0 else 1

def minimumOffset {T : Type} [Fintype T] [Nonempty T] (offset : T → ℕ) : ℕ :=
  finiteMinimum offset

def unionAtFloor {A J T : Type} [DecidableEq A] [Fintype T] [Nonempty T]
    (offset : T → ℕ) (roots : T → J → Finset A) (j : J) : Finset A :=
  (Finset.univ.filter (fun t => offset t = minimumOffset offset)).biUnion (fun t => roots t j)

def violations {A J : Type} [DecidableEq A] [Fintype J]
    (allowed roots : J → Finset A) : ℕ :=
  (Finset.univ.filter (fun j => (roots j \ allowed j).Nonempty)).card

def minimumBox {A J : Type} [DecidableEq A] [Fintype A]
    (allowed roots : J → Finset A) (j : J) : Finset A :=
  if (roots j \ allowed j).Nonempty then roots j \ allowed j
  else roots j ∪ (Finset.univ \ allowed j)

def unitEnvelope {A J T : Type} [DecidableEq A] [Fintype J] [Fintype T] [Nonempty T]
    (offset : T → ℕ) (roots : T → J → Finset A) (x : J → A) : ℕ :=
  finiteMinimum (fun t => unitProfile (offset t) (roots t) x)

inductive Tree (X : Type) where
  | leaf (label : X)
  | fork (left right : Tree X)

open _root_.CompartmentProfiles.Tree

def unitMessage {X : Type} (column : X → Bool) : Tree X → Bool → ℕ
  | leaf x, parent => unitChange (column x) parent
  | fork left right, parent =>
    min (unitMessage column left false + unitMessage column right false + unitChange parent false)
        (unitMessage column left true + unitMessage column right true + unitChange parent true)

def treeScore {X : Type} (column : X → Bool) (T : Tree X) : ℕ :=
  min (unitMessage column T false) (unitMessage column T true)

def joinedQuartet {X : Type} (p a b c : Tree X) (topology : Fin 3) : Tree X :=
  if topology = 0 then fork (fork p a) (fork b c)
  else if topology = 1 then fork (fork p b) (fork a c)
  else fork (fork p c) (fork a b)

def fullColumns (a b : Bool) : Fin 3 → Fin 5 → Bool :=
  ![![false, true, a, Bool.not a, Bool.not a],
    ![false, true, b, Bool.not b, Bool.not b],
    ![true, true, false, true, false]]

def singleColumns (a b : Bool) : Fin 3 → Fin 4 → Bool :=
  ![![a, a, Bool.not a, Bool.not a],
    ![b, b, Bool.not b, Bool.not b],
    ![true, false, true, false]]

def reversalExact (a b : Bool) (topology : Fin 3) : ℕ :=
  ∑ j : Fin 3, treeScore (fullColumns a b j)
    (joinedQuartet (fork (leaf 0) (leaf 1)) (leaf 2) (leaf 3) (leaf 4) topology)

def reversalSingle (a b : Bool) (topology : Fin 3) : ℕ :=
  ∑ j : Fin 3, treeScore (singleColumns a b j)
    (joinedQuartet (leaf 0) (leaf 1) (leaf 2) (leaf 3) topology)

def rootedTriple {X : Type} (a b c : Tree X) (singleton : Fin 3) : Tree X :=
  if singleton = 0 then fork (fork b c) a
  else if singleton = 1 then fork (fork a c) b
  else fork (fork a b) c

def freeColumns : Fin 2 → Fin 3 → Bool :=
  ![![false, false, true], ![false, true, false]]

def freeTripleProfile (a b : Bool) : ℕ :=
  finiteMinimum (fun t : Fin 3 =>
    let T := rootedTriple (leaf 0) (leaf 1) (leaf 2) t
    unitMessage (freeColumns 0) T a + unitMessage (freeColumns 1) T b)

abbrev BlockLeaf (k : ℕ) := Fin k × Fin 3 × Bool
abbrev BlockSite (k : ℕ) := Fin k × Fin 3

def privateColumn {k : ℕ} (site : BlockSite k) (taxon : BlockLeaf k) : Bool :=
  if site.1 = taxon.1 then decide (site.2 = taxon.2.1) else taxon.2.2

def blockCherry {k : ℕ} (block : Fin k) (cherry : Fin 3) : Tree (BlockLeaf k) :=
  fork (leaf (block, cherry, false)) (leaf (block, cherry, true))

def joinBlocks {X : Type} : List (Tree X) → Option (Tree X)
  | [] => none
  | head :: rest => some ((joinBlocks rest).elim head (fork head))

def assembledTree {k : ℕ} (association : Fin k → Fin 3) : Option (Tree (BlockLeaf k)) :=
  joinBlocks ((List.finRange k).map fun i =>
    rootedTriple (blockCherry i 0) (blockCherry i 1) (blockCherry i 2) (association i))

def blockProfile {k : ℕ} (association desired : Fin k → Fin 3) : ℕ :=
  match assembledTree association with
  | none => 0
  | some T =>
    ∑ j : BlockSite k, unitMessage (privateColumn j) T (decide (j.2 = desired j.1))

def blockFloor (k : ℕ) : ℕ := 3 * k * (3 * (k - 1) + 1)

end CompartmentProfiles
