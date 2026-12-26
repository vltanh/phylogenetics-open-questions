module

public import Mathlib

@[expose] public section

namespace LongEdgeParsimony

open scoped BigOperators

abbrev Bits (b : ℕ) := Fin b → Bool
abbrev Signed (M : ℕ) := Fin M × Bool
abbrev Extremity (M : ℕ) := Fin M × Bool
abbrev Adjacency (M : ℕ) := Finset (Extremity M)

def WordOK {M : ℕ} (w : List (Signed M)) : Prop :=
  (w.map Prod.fst).Nodup ∧ w.length = M

abbrev Genome (M : ℕ) := {w : List (Signed M) // WordOK w}

def Joint {M : ℕ} (a b : Signed M) : Adjacency M := {(a.1, !a.2), (b.1, b.2)}

def Adj {M : ℕ} (g : Genome M) : Finset (Adjacency M) :=
  ((g.val.zip (g.val.tail ++ g.val.take 1)).map fun p => Joint p.1 p.2).toFinset

def BDistance {M : ℕ} (g h : Genome M) : ℕ :=
  ((Adj g \ Adj h).card + (Adj h \ Adj g).card) / 2

def ReverseSigned {M : ℕ} (w : List (Signed M)) : List (Signed M) :=
  w.reverse.map fun a => (a.1, !a.2)

def Rotated {M : ℕ} (w z : List (Signed M)) : Prop :=
  ∃ k ≤ w.length, z = w.drop k ++ w.take k

def SameCircular {M : ℕ} (g h : Genome M) : Prop :=
  Rotated g.val h.val ∨ Rotated (ReverseSigned g.val) h.val

def Inversion {M : ℕ} (g h : Genome M) : Prop :=
  ∃ (w z : Genome M) (k : ℕ), SameCircular g w ∧
    0 < k ∧ k ≤ M ∧ z.val = ReverseSigned (w.val.take k) ++ w.val.drop k ∧
    SameCircular z h

inductive InversionWalk {M : ℕ} : Genome M → Genome M → ℕ → Prop
  | zero {g h} : SameCircular g h → InversionWalk g h 0
  | step {g h k d} : Inversion g h → InversionWalk h k d → InversionWalk g k (d+1)

noncomputable def IDistance {M : ℕ} (g h : Genome M) : ℕ :=
  sInf {d | InversionWalk g h d}

structure BinaryTree (V : Type*) [DecidableEq V] [Fintype V] where
  graph : SimpleGraph V
  isTree : graph.IsTree
  binary : ∀ v, (graph.neighborSet v).ncard ∈ ({1, 3} : Set ℕ)
  atLeastThreeLeaves : 3 ≤ {v | (graph.neighborSet v).ncard = 1}.ncard

variable {V : Type*} [DecidableEq V] [Fintype V]

noncomputable def Leaves (T : BinaryTree V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (T.graph.neighborSet v).ncard = 1)

noncomputable def Edges (T : BinaryTree V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ T.graph.edgeSet)

noncomputable def Boundary (T : BinaryTree V) (U : Finset V) : Finset (Sym2 V) := by
  classical
  exact (Edges T).filter fun e =>
    (∃ v ∈ U, v ∈ e) ∧ ∃ w ∉ U, w ∈ e

noncomputable def Components (T : BinaryTree V) (U : Finset V) : ℕ :=
  Nat.card (T.graph.induce (↑U : Set V)).ConnectedComponent

def Fits (T : BinaryTree V) {S : Type*} (observed : V → S) (assign : V → S) : Prop :=
  ∀ v ∈ Leaves T, assign v = observed v

noncomputable def EdgeSum (T : BinaryTree V) {S : Type*}
    (d : S → S → ℕ) (assign : V → S) : ℕ :=
  ∑ e ∈ Edges T, d (assign (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).1) (assign (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).2)

noncomputable def Minimum {S : Type*} (cost : (V → S) → ℕ) (T : BinaryTree V)
    (observed : V → S) : ℕ := sInf {x | ∃ A, Fits T observed A ∧ x = cost A}

noncomputable def BitsCost (T : BinaryTree V) (assign : V → Bool) : ℕ := by
  classical
  exact (Boundary T (Finset.univ.filter (fun v => assign v = true))).card

noncomputable def BinaryMinimum (T : BinaryTree V) {b : ℕ} (D : V → Bits b) : ℕ :=
  ∑ i : Fin b, Minimum (BitsCost T) T (fun v => D v i)

noncomputable def BCost (T : BinaryTree V) {M : ℕ} (A : V → Genome M) : ℕ :=
  EdgeSum T BDistance A

/-- Use a representative pair of each unordered edge to evaluate inversion cost. -/
noncomputable def ICost (T : BinaryTree V) {M : ℕ} (A : V → Genome M) : ℕ :=
  EdgeSum T IDistance A

structure Layout (M b : ℕ) where
  guard : Fin (b+1) → Fin M
  locus : Fin b → Fin M
  distinct : Function.Injective (Sum.elim guard locus)

def CoreWord {M b : ℕ} (L : Layout M b) (s : Bits b) : List (Signed M) :=
  (List.ofFn fun i : Fin b => [(L.guard i.castSucc, true), (L.locus i, s i)]).flatten
   ++ [(L.guard (Fin.last b), true)]

def Feature {M b : ℕ} (L : Layout M b) (i : Fin b) (side sign : Bool) :
    Adjacency M :=
  if side then Joint (L.locus i, sign) (L.guard i.succ, true)
  else Joint (L.guard i.castSucc, true) (L.locus i, sign)

structure Padding (M q : ℕ) where
  left : Fin M
  right : Fin M
  marker : Fin q → Fin M
  qPositive : 0 < q

def PadEnds {M q : ℕ} (P : Padding M q) : Finset (Extremity M) :=
  ((Finset.univ : Finset (Fin q × Bool)).image fun p => (P.marker p.1, p.2)) ∪
    {(P.left, false), (P.right, true)}

def PadWord {M q : ℕ} (P : Padding M q) (step : ℕ) : List (Signed M) :=
  [(P.left, true)] ++
    (List.ofFn fun i : Fin q =>
      (P.marker ⟨((i.val+2)*step) % q, Nat.mod_lt _ P.qPositive⟩, true)) ++
    [(P.right, true)]

noncomputable def Support {M : ℕ} (A : V → Genome M) (f : Adjacency M) : Finset V :=
  Finset.univ.filter (fun v => f ∈ Adj (A v))

/-- The unique edge witnessing one unit of change for an observed split. -/
def IsSplitEdge (T : BinaryTree V) (s : V → Bool) (e : Sym2 V) : Prop :=
  ∃ A : V → Bool, Fits T s A ∧
    Boundary T (Finset.univ.filter fun v => A v = true) = {e}

def PatternsOn {b : ℕ} (D : V → Bits b) (T : BinaryTree V) (i j : Fin b)
    (a c : Bool) : Prop :=
  ∃ v ∈ Leaves T, D v i = a ∧ D v j = c

def Eligible {b : ℕ} (D : V → Bits b) (T : BinaryTree V) (K : Finset (Fin b))
    (x : Bits b) : Prop := ∀ i ∈ K, ∀ j ∈ K, PatternsOn D T i j (x i) (x j)

/-- A weighted coordinate cube. An edge witnesses exactly one coordinate change. -/
def CubeEdge {b : ℕ} (K : Finset (Fin b)) (x y : Bits b) : Prop :=
  ∃ i ∈ K, x i ≠ y i ∧ ∀ j ≠ i, x j = y j

noncomputable def CubeLength {b : ℕ} (w : Fin b → ℕ) (x y : Bits b) : ℕ :=
  ∑ i : Fin b, if x i = y i then 0 else w i

noncomputable def Project {b : ℕ} (K : Finset (Fin b)) (x : Bits b) : Bits b :=
  fun i => if i ∈ K then x i else false

def SteinerWitness {b : ℕ} (D : V → Bits b) (T : BinaryTree V)
    (K : Finset (Fin b)) (E : Finset (Bits b × Bits b)) : Prop :=
  (∀ e ∈ E, CubeEdge K e.1 e.2 ∧ Eligible D T K e.1 ∧ Eligible D T K e.2) ∧
    ∀ a ∈ Leaves T, ∀ c ∈ Leaves T,
      Relation.ReflTransGen (fun x y => (x,y) ∈ E ∨ (y,x) ∈ E)
        (Project K (D a)) (Project K (D c))

noncomputable def SteinerMinimum {b : ℕ} (D : V → Bits b) (T : BinaryTree V)
    (w : Fin b → ℕ) (K : Finset (Fin b)) : ℕ :=
  sInf {r | ∃ E, SteinerWitness D T K E ∧
    r = ∑ e ∈ E, CubeLength w e.1 e.2}

def Incompatible {b : ℕ} (D : V → Bits b) (T : BinaryTree V) (i j : Fin b) : Prop :=
  i ≠ j ∧ ∀ a c, PatternsOn D T i j a c

def ComponentPartition {b : ℕ} (D : V → Bits b) (T : BinaryTree V)
    (parts : Finset (Finset (Fin b))) : Prop :=
  ∀ K, K ∈ parts ↔ ∃ i, ∀ j, j ∈ K ↔ Relation.ReflTransGen (Incompatible D T) i j

end LongEdgeParsimony
