module

public import Mathlib

open scoped BigOperators

@[expose] public noncomputable section

namespace RowParallel

def ValidPath (edge : ℕ → ℕ → Option ℝ) (u v : ℕ) (path : List ℕ) : Prop :=
  path.head? = some u ∧ path.getLast? = some v ∧ path.Nodup ∧
    ∀ a b, (a, b) ∈ path.zip path.tail → (edge a b).isSome

structure Tree (n : ℕ) where
  vertices : Finset ℕ
  edge : ℕ → ℕ → Option ℝ
  neighbors : ℕ → List (ℕ × ℝ)
  leaf : Fin n → Option ℕ
  leaf_in_vertices : ∀ x u, leaf x = some u → u ∈ vertices
  leaf_unique : ∀ x y u, leaf x = some u → leaf y = some u → x = y
  at_least_one_leaf : ∃ x u, leaf x = some u
  leaf_degree : ∀ x u, leaf x = some u → (neighbors u).length ≤ 1
  edge_symmetric : ∀ u v, edge u v = edge v u
  edge_in_vertices : ∀ u v w, edge u v = some w → u ∈ vertices ∧ v ∈ vertices
  edge_nonnegative : ∀ u v w, edge u v = some w → 0 ≤ w
  no_loops : ∀ u, edge u u = none
  neighbors_nodup : ∀ u, ((neighbors u).map Prod.fst).Nodup
  neighbors_spec : ∀ u v w, (v, w) ∈ neighbors u ↔ edge u v = some w
  route : ℕ → ℕ → List ℕ
  route_valid : ∀ u v, u ∈ vertices → v ∈ vertices → ValidPath edge u v (route u v)
  route_unique : ∀ u v path, u ∈ vertices → v ∈ vertices →
    ValidPath edge u v path → path = route u v
  scale : ℝ
  scale_nonnegative : 0 ≤ scale

def pathDistance {n : ℕ} (tree : Tree n) (u v : ℕ) : ℝ :=
  let path := tree.route u v
  ((path.zip path.tail).map fun (a, b) => (tree.edge a b).getD 0).sum

def leafDistance {n : ℕ} (tree : Tree n) (x y : Fin n) : Option ℝ := do
  let u ← tree.leaf x
  let v ← tree.leaf y
  return pathDistance tree u v

def diameter {n : ℕ} (tree : Tree n) : ℝ :=
  (Finset.univ : Finset (Fin n × Fin n)).toList.foldl
    (fun best (x, y) => max best ((leafDistance tree x y).getD 0)) 0

def diameterScale {n : ℕ} (tree : Tree n) : ℝ :=
  if 0 < diameter tree then (diameter tree)⁻¹ else 1

def walkFrom {n : ℕ} (tree : Tree n) :
    ℕ → Option ℕ → ℕ → ℝ → List (ℕ × ℝ)
  | 0, _, _, _ => []
  | fuel + 1, parent, u, distance =>
    (u, distance) :: (tree.neighbors u).flatMap (fun (v, weight) =>
      if parent = some v then [] else walkFrom tree fuel (some u) v (distance + weight))

def walk {n : ℕ} (tree : Tree n) (root : ℕ) : List (ℕ × ℝ) :=
  walkFrom tree tree.vertices.card none root 0

def visitedDistance {n : ℕ} (tree : Tree n) (x y : Fin n) : Option ℝ := do
  let u ← tree.leaf x
  let v ← tree.leaf y
  let entry ← (walk tree u).find? (fun entry => entry.1 == v)
  return entry.2

def statistic (scale : ℝ) (value : Option ℝ) : ℝ × ℕ :=
  match value with
  | none => (0, 0)
  | some distance => (scale * distance, 1)

def finish (total : ℝ) (count : ℕ) : Option ℝ :=
  if count = 0 then none else some (total / (count : ℝ))

def exactMean {n k : ℕ} (trees : Fin k → Tree n) (x y : Fin n) : Option ℝ :=
  let contribution := fun g => statistic (trees g).scale (leafDistance (trees g) x y)
  finish (∑ g, (contribution g).1) (∑ g, (contribution g).2)

def shardStat {n k : ℕ} (trees : Fin k → Tree n) (group : Finset (Fin k))
    (x y : Fin n) : ℝ × ℕ :=
  let contribution := fun g => statistic (trees g).scale (visitedDistance (trees g) x y)
  (∑ g ∈ group, (contribution g).1, ∑ g ∈ group, (contribution g).2)

def prefixBefore (costs : List ℕ) (j : ℕ) : ℕ :=
  (costs.take j).sum

def bucketLoad (costs : List ℕ) (width bucket : ℕ) : ℕ :=
  ∑ j : Fin costs.length,
    if prefixBefore costs j.val / width = bucket then costs[j.val]'j.isLt else 0

def work {n : ℕ} (costs : Fin n → List ℕ) : ℕ :=
  n * n + ∑ x, (costs x).sum

def ceilDiv (total processors : ℕ) : ℕ :=
  (total + processors - 1) / processors

def groupCount (costs : List ℕ) (width : ℕ) : ℕ :=
  costs.sum / width + 1

end RowParallel
