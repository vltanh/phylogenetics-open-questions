import Mathlib

noncomputable section
open scoped Classical

namespace TrailIntervals

abbrev Edge := ℕ × ℕ
abbrev Character (n : ℕ) := Fin n → Bool

def orderedEdge (u v : ℕ) : Edge := (min u v, max u v)

structure Phylogeny (n : ℕ) where
  vertices : Finset ℕ
  edges : Finset Edge

def Phylogeny.adjacent {n : ℕ} (T : Phylogeny n) (u v : ℕ) : Prop :=
  orderedEdge u v ∈ T.edges

def Phylogeny.neighbors {n : ℕ} (T : Phylogeny n) (u : ℕ) : Finset ℕ :=
  T.vertices.filter fun v => orderedEdge u v ∈ T.edges

def IsPath (adj : ℕ → ℕ → Prop) (u v : ℕ) (walk : List ℕ) : Prop :=
  walk.head? = some u ∧ walk.getLast? = some v ∧ walk.Nodup ∧
    walk.IsChain adj

def Phylogeny.valid {n : ℕ} (T : Phylogeny n) : Prop :=
  (∀ x : Fin n, x.val ∈ T.vertices) ∧
  (∀ e ∈ T.edges, e.1 ∈ T.vertices ∧ e.2 ∈ T.vertices ∧ e.1 < e.2) ∧
  (∀ u ∈ T.vertices, ∀ v ∈ T.vertices, ∃! p, IsPath T.adjacent u v p) ∧
  (∀ u ∈ T.vertices, if u < n then (T.neighbors u).card = 1
    else 3 ≤ (T.neighbors u).card)

def Phylogeny.binary {n : ℕ} (T : Phylogeny n) : Prop :=
  T.valid ∧ ∀ u ∈ T.vertices, n ≤ u → (T.neighbors u).card = 3

def Phylogeny.restAdjacent {n : ℕ} (T : Phylogeny n) (cut : Edge) (u v : ℕ) :
    Prop :=
  orderedEdge u v ∈ T.edges.erase cut

def Phylogeny.displays {n : ℕ} (T : Phylogeny n) (c : Character n) : Prop :=
  ∃ u v, orderedEdge u v ∈ T.edges ∧
    ∀ x : Fin n, c x = true ↔ ∃ p, IsPath (T.restAdjacent (orderedEdge u v)) u x.val p

def Phylogeny.refines {n : ℕ} (R T : Phylogeny n) : Prop :=
  ∀ c : Character n, T.displays c → R.displays c

def nontrivial {n : ℕ} (c : Character n) : Prop :=
  (∃ x y, x ≠ y ∧ c x = true ∧ c y = true) ∧
  (∃ x y, x ≠ y ∧ c x = false ∧ c y = false)

def incompatible {n : ℕ} (c d : Character n) : Prop :=
  ∀ a b : Bool, ∃ x : Fin n, c x = a ∧ d x = b

noncomputable def hardScore {n : ℕ} (T : Phylogeny n) (c : Character n) : ℕ :=
  sInf {k | ∃ f : ℕ → Bool, (∀ x : Fin n, f x.val = c x) ∧
    k = (T.edges.filter fun e => f e.1 ≠ f e.2).card}

noncomputable def vertexCut {n : ℕ} (T : Phylogeny n) (c : Character n) : ℕ :=
  sInf {k | ∃ Z : Finset ℕ, Z ⊆ T.vertices ∧ k = Z.card ∧
    ∀ x y : Fin n, c x ≠ c y → ∀ p, IsPath T.adjacent x.val y.val p →
      ∃ u ∈ p, u ∈ Z}

def labeledIso {n : ℕ} (T U : Phylogeny n) : Prop :=
  ∃ e : Equiv.Perm ℕ, (∀ i : Fin n, e i.val = i.val) ∧
    T.vertices.map e.toEmbedding = U.vertices ∧
    ∀ u v, T.adjacent u v ↔ U.adjacent (e u) (e v)

def afterPruning {n : ℕ} (U : Phylogeny n) (p q l r : ℕ) : Finset Edge :=
  insert (orderedEdge l r)
    (((U.edges.erase (orderedEdge p q)).erase (orderedEdge p l)).erase (orderedEdge p r))

def oneSPR {n : ℕ} (U V : Phylogeny n) : Prop :=
  U.binary ∧ V.binary ∧ ∃ p q l r x y : ℕ,
    n ≤ p ∧ l ≠ r ∧ q ≠ l ∧ q ≠ r ∧
    U.neighbors p = {q, l, r} ∧
    orderedEdge x y ∈ afterPruning U p q l r ∧
    (∃ walk, IsPath (U.restAdjacent (orderedEdge p q)) p x walk) ∧
    labeledIso
      ⟨U.vertices, insert (orderedEdge p q) (insert (orderedEdge p x)
        (insert (orderedEdge p y) ((afterPruning U p q l r).erase (orderedEdge x y))))⟩
      V

inductive Steps {n : ℕ} : ℕ → Phylogeny n → Phylogeny n → Prop
  | zero (U : Phylogeny n) : Steps 0 U U
  | succ {U V W : Phylogeny n} {k : ℕ} :
      oneSPR U V → Steps k V W → Steps (k + 1) U W

noncomputable def trailPool {n : ℕ} (S T : Phylogeny n) : Finset (Character n) := by
  classical
  exact Finset.univ.filter fun c => nontrivial c ∧
    (T.displays c ∨ (S.displays c ∧ ∃ d, T.displays d ∧ incompatible c d))

def intervalDistance (x lo hi : ℕ) : ℕ := max (lo - x) (x - hi)

noncomputable def searchBound {n : ℕ} (P : Finset (Character n)) (U T : Phylogeny n) :
    ℕ :=
  P.sup fun c => intervalDistance (hardScore U c) (vertexCut T c) (hardScore T c)

def backboneEndpoint {n : ℕ} (T : Phylogeny n) (u : ℕ) : Prop :=
  n ≤ u ∧ (T.neighbors u |>.filter fun v => n ≤ v).card = 1

end TrailIntervals
