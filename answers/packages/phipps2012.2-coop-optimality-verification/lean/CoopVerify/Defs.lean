module

public import Mathlib.Tactic
public import Mathlib.Basic.NNReal.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

abbrev Vertex := ℕ

structure Edge where
  left : Vertex
  right : Vertex
  length : ℝ≥0
  deriving DecidableEq

abbrev Graph := List Edge

def Graph.edgesAt (G : Graph) (v : Vertex) : Graph :=
  G.filter fun e => e.left = v ∨ e.right = v

def degree (G : Graph) (v : Vertex) : ℕ :=
  (G.filter fun e => e.left = v).length + (G.filter fun e => e.right = v).length

def vertices (G : Graph) : Finset Vertex :=
  (G.flatMap fun e => [e.left, e.right]).toFinset

def Link (G : Graph) (x y : Vertex) (w : ℝ≥0) : Prop :=
  ∃ e ∈ G, e.length = w ∧
    ((e.left = x ∧ e.right = y) ∨ (e.left = y ∧ e.right = x))

inductive PathWeight (G : Graph) : Vertex → Vertex → ℝ≥0 → Prop
  | nil (v : Vertex) : PathWeight G v v 0
  | cons {x y z : Vertex} {w w' : ℝ≥0} :
      Link G x y w → PathWeight G y z w' → PathWeight G x z (w + w')

def IsDistance (G : Graph) (x y : Vertex) (d : ℝ≥0) : Prop :=
  IsLeast {w | PathWeight G x y w} d

def Connected (G : Graph) (x y : Vertex) : Prop := ∃ w, PathWeight G x y w

def IsBridge (G : Graph) (e : Edge) : Prop :=
  e ∈ G ∧ ¬ Connected (G.filter (· ≠ e)) e.left e.right

/-- A sequence from one endpoint of a bridge path to the other. -/
structure BridgeChain (G : Graph) where
  points : List Vertex
  distinct : points.Nodup
  size : 2 ≤ points.length
  steps : ∀ i : ℕ, ∀ (hi : i + 1 < points.length),
    ∃ e ∈ G, IsBridge G e ∧ 0 < e.length ∧
      let u := points.get ⟨i, by omega⟩
      let v := points.get ⟨i + 1, hi⟩
      (e.left = u ∧ e.right = v) ∨ (e.left = v ∧ e.right = u)
  degreeTwo : ∀ i : ℕ, ∀ (hi : i + 1 < points.length),
    0 < i → degree G (points.get ⟨i, by omega⟩) = 2

def Repels {α : Type} (D : α → α → ℝ≥0) (s t u v : α) : Prop :=
  D s t + D u v < max (D s u + D t v) (D s v + D t u)

def data : Fin 9 → Fin 9 → ℕ :=
  ![![0,14,32,44,44,38,30,24,6],
    ![14,0,18,30,30,24,22,16,20],
    ![32,18,0,12,34,30,40,34,38],
    ![44,30,12,0,22,28,50,46,50],
    ![44,30,34,22,0,6,28,34,50],
    ![38,24,30,28,6,0,22,28,44],
    ![30,22,40,50,28,22,0,6,24],
    ![24,16,34,46,34,28,6,0,18],
    ![6,20,38,50,50,44,24,18,0]]

def referenceTaxon : Fin 9 → Vertex := ![0, 1, 3, 4, 5, 6, 7, 8, 9]

def cyclePairs (word : List Vertex) : List (Vertex × Vertex) :=
  word.zip (word.tail ++ word.take 1)

def reference : Graph :=
  ((cyclePairs (List.range 10)).zip
      ([14, 6, 12, 12, 22, 6, 22, 6, 18, 6] : List ℝ≥0)).map
      (fun ((x, y), w) => ⟨x, y, w⟩) ++ [⟨1, 8, 16⟩, ⟨2, 6, 18⟩]

abbrev Unweighted := List (Vertex × Vertex)

def OnEdges (G : Unweighted) (path : List Vertex) : Prop :=
  ∀ edge ∈ List.zip path path.tail, edge ∈ G ∨ (edge.2, edge.1) ∈ G

def ValidPath (G : Unweighted) (path : List Vertex) (u v : Vertex) : Prop :=
  path.Nodup ∧ path.head? = some u ∧ path.getLast? = some v ∧ OnEdges G path

def disjointPaths (p q : List Vertex) : Prop := Disjoint p.toFinset q.toFinset

def HasRepellingSelection (G : Unweighted) : Prop :=
  ∃ paths : Fin 9 → Fin 9 → List Vertex,
    (∀ i j, ValidPath G (paths i j) i.val j.val) ∧
    ∀ s t u v,
      Repels (fun i j => (data i j : ℝ≥0)) s t u v →
      disjointPaths (paths s t) (paths u v)

def endpoint (slot fallback : ℕ) : ℕ :=
  if slot % 2 = 0 then slot / 2 else fallback

/-- The exterior cycle with the two possible added attachment vertices. -/
def thetaCore (i j : ℕ) : Unweighted :=
  let a := endpoint i 9
  let b := endpoint j 10
  let word := (List.range 9).flatMap fun x =>
    [x] ++ (if i = 2 * x + 1 then [a] else []) ++ (if j = 2 * x + 1 then [b] else [])
  cyclePairs word ++ [(a, b)]

def rotated (r : ℕ) : List Vertex := (List.range 9).map fun k => (r + k) % 9

def figureEight (r k : ℕ) (labeled : Bool) : Unweighted :=
  let word := rotated r
  if labeled then
    cyclePairs (word.take (k + 1)) ++ cyclePairs (r % 9 :: word.drop (k + 1))
  else
    cyclePairs (9 :: word.take k) ++ cyclePairs (9 :: word.drop k)

end
end CoopVerify
