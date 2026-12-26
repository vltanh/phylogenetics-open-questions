module
public import Mathlib
@[expose] public noncomputable section

namespace WeightedPaths
open scoped Classical BigOperators

abbrev Taxa := Finset ℕ
abbrev System := Finset Taxa

structure Graph (n : ℕ) where
  verts : Finset ℕ
  edges : Finset (ℕ × ℕ)
  lab : Fin n → ℕ

def adj {n} (G : Graph n) (a b : ℕ) : Prop := (a,b) ∈ G.edges ∨ (b,a) ∈ G.edges

instance adjDecidable {n : ℕ} (G : Graph n) (a b : ℕ) : Decidable (adj G a b) := by
  unfold adj
  infer_instance

def nbr {n} (G : Graph n) (v : ℕ) : Finset ℕ :=
  G.verts.filter (fun u => (v,u) ∈ G.edges ∨ (u,v) ∈ G.edges)

def labels {n} (G : Graph n) := Finset.univ.image G.lab
def incident (A : Finset (ℕ × ℕ)) := A.image Prod.fst ∪ A.image Prod.snd
def connected {n} (G : Graph n) : Prop := ∀ a ∈ G.verts, ∀ b ∈ G.verts,
  Relation.ReflTransGen (adj G) a b

def binary {n} (G : Graph n) : Prop := 2≤n ∧ Function.Injective G.lab ∧
  labels G ⊆ G.verts ∧ incident G.edges ⊆ G.verts ∧ (∀ e ∈ G.edges, e.1≠e.2 ∧ (e.2,e.1) ∉ G.edges) ∧
  connected G ∧ ∀ v ∈ G.verts, (nbr G v).card = if v ∈ labels G then 1 else 3

def without {n} (G : Graph n) (e : ℕ × ℕ) (a b : ℕ) : Prop :=
  adj G a b ∧ (a,b)≠e ∧ (b,a)≠e

def bridge {n} (G : Graph n) (e : ℕ × ℕ) : Prop :=
  e ∈ G.edges ∧ ¬Relation.ReflTransGen (without G e) e.1 e.2

def blob {n} (G : Graph n) (v : ℕ) : Finset ℕ := by
  classical
  exact G.verts.filter (Relation.ReflTransGen
    (fun a b => adj G a b ∧ ¬bridge G (a,b) ∧ ¬bridge G (b,a)) v)

def blockRank {n} (G : Graph n) (B : Finset ℕ) :=
  (G.edges.filter (fun e => e.1 ∈ B ∧ e.2 ∈ B)).card + 1 - B.card

def bounded {n} (G : Graph n) (k : ℕ) : Prop := ∀ v ∈ G.verts, blockRank G (blob G v) ≤ k

def isomorphic {n} (G H : Graph n) : Prop :=
  ∃ f g : ℕ → ℕ, G.verts.image f=H.verts ∧ H.verts.image g=G.verts ∧
    (∀ v ∈ G.verts, g (f v)=v) ∧ (∀ w ∈ H.verts, f (g w)=w) ∧
    (∀ x, f (G.lab x)=H.lab x) ∧ ∀ a ∈ G.verts, ∀ b ∈ G.verts, adj G a b ↔ adj H (f a) (f b)

def routes {n} (G : Graph n) (i j : Fin n) : Finset (List ℕ) := by
  classical
  exact (G.verts.powerset.biUnion (fun s => s.toList.permutations.toFinset)).filter (fun w =>
    w.head?=some (G.lab i) ∧ w.getLast?=some (G.lab j) ∧ ∀ e ∈ w.zip w.tail, adj G e.1 e.2)

structure Weighted (n : ℕ) where
  graph : Graph n
  weights : ℕ × ℕ → ℝ

def value {n} (F : Weighted n) (a b : ℕ) := if (a,b) ∈ F.graph.edges then F.weights (a,b) else F.weights (b,a)
def positive {n} (F : Weighted n) : Prop := ∀ e ∈ F.graph.edges, 0<F.weights e
def cost {n} (F : Weighted n) := ∑ e ∈ F.graph.edges, F.weights e
def lengthOf {n} (F : Weighted n) (w : List ℕ) :=
  ((w.zip w.tail).map (fun e => value F e.1 e.2)).sum

abbrev Table (n : ℕ) := Fin n → Fin n → Multiset ℝ

def realizes {n} (F : Weighted n) (D : Table n) : Prop :=
  binary F.graph ∧ bounded F.graph 2 ∧ positive F ∧
  ∀ i j, i<j → (routes F.graph i j).val.map (lengthOf F)=D i j

def weightedIso {n} (F H : Weighted n) : Prop :=
  ∃ f g : ℕ → ℕ, F.graph.verts.image f=H.graph.verts ∧
    (∀ v ∈ F.graph.verts, g (f v)=v) ∧ (∀ i, f (F.graph.lab i)=H.graph.lab i) ∧
    (∀ u ∈ F.graph.verts, ∀ v ∈ F.graph.verts, adj F.graph u v ↔ adj H.graph (f u) (f v)) ∧
    ∀ e ∈ F.graph.edges, F.weights e=value H (f e.1) (f e.2)

def optimal {n} (D : Table n) (F : Weighted n) := realizes F D ∧
  ∀ H, realizes H D → cost F≤cost H

@[ext] structure EdgeVector (α : Type) where
  l : α
  m : α
  r : α
  a : α
  b : α
  c : α
  p : α
  q : α
  h : α
  deriving DecidableEq

abbrev WeightVector := EdgeVector ℝ

def EdgeVector.map {α β : Type} (f : α → β) (v : EdgeVector α) : EdgeVector β :=
  ⟨f v.l, f v.m, f v.r, f v.a, f v.b, f v.c, f v.p, f v.q, f v.h⟩

def theta (v : WeightVector) : Weighted 3 :=
  let E : Finset (ℕ × ℕ) := {(3,5),(5,6),(6,4),(3,7),(7,4),(3,4),(0,5),(1,6),(2,7)}
  let weight : ℕ × ℕ → ℝ := fun e =>
    match e with
    | (3,5) => v.l | (5,6) => v.m | (6,4) => v.r
    | (3,7) => v.a | (7,4) => v.b | (3,4) => v.c
    | (0,5) => v.p | (1,6) => v.q | (2,7) => v.h | _ => 0
  ⟨⟨Finset.range 8,E,Fin.val⟩,weight⟩

def targetTable : Table 3 := fun i j =>
  if i=0 ∧ j=1 then {12,14,26} else if i=0 ∧ j=2 then {12,18,20,30} else {8,20,22,30}

def first : Weighted 3 := theta ⟨4,10,2,13,3,2,2,2,1⟩
def second : Weighted 3 := theta ⟨6,10,4,12,2,2,1,1,1⟩

def diamondData (L d : ℝ) : Table 2 := fun _ _ => {L,L,L+d,L+d}

def uniqueCenter : WeightVector := ⟨16,14,18,22,2,10,3,4,1⟩
def multipleCenter : WeightVector := ⟨4,10,2,13,3,2,2,2,1⟩

def coordinates {α : Type} (w : EdgeVector α) : List α := [w.l,w.m,w.r,w.a,w.b,w.c,w.p,w.q,w.h]
def nearCenter (u v : WeightVector) : Prop :=
  ∀ ab ∈ (coordinates u).zip (coordinates v), |ab.1-ab.2|<1/100

def dataAt (v : WeightVector) : Table 3 := fun i j =>
  (routes (theta v).graph i j).val.map (lengthOf (theta v))

abbrev PathRows (α : Type) := List α × List α × List α

/-- The ordered path sums along the fixed three-port theta. -/
def readings {α : Type} [Add α] (w : EdgeVector α) : PathRows α :=
  ([w.m + w.p + w.q, w.l + w.c + w.r + w.p + w.q, w.l + w.a + w.b + w.r + w.p + w.q],
   [w.l + w.a + w.p + w.h, w.m + w.r + w.b + w.p + w.h,
    w.l + w.c + w.b + w.p + w.h, w.m + w.r + w.c + w.a + w.p + w.h],
   [w.r + w.b + w.q + w.h, w.m + w.l + w.a + w.q + w.h,
    w.r + w.c + w.a + w.q + w.h, w.m + w.l + w.c + w.b + w.q + w.h])

def twiceInverse {α : Type} [Ring α] (data : PathRows α) : EdgeVector α :=
  let u := data.1[0]?.getD 0
  let v := data.1[1]?.getD 0
  let t := data.1[2]?.getD 0
  let i := data.2.1[0]?.getD 0
  let j := data.2.1[1]?.getD 0
  let k := data.2.1[2]?.getD 0
  let f := data.2.1[3]?.getD 0
  let s := data.2.2[0]?.getD 0
  let d := data.2.2[1]?.getD 0
  ⟨-u+v+j-f-s+d, -i+j-s+d, -u+v+j-k, -v+t-j+f, -v+t-i+k,
    -i-j+k+f, u+i-d, u-j+s, -t+i+s⟩

def residual {α : Type} [Ring α] (xz yz : List α) : Prop :=
  yz[2]?.getD 0 = yz[0]?.getD 0 - xz[1]?.getD 0 + xz[3]?.getD 0 ∧
  yz[3]?.getD 0 = yz[1]?.getD 0 - xz[0]?.getD 0 + xz[2]?.getD 0

instance residualDecidable (xz yz : List ℤ) : Decidable (residual xz yz) := by
  unfold residual
  infer_instance

def exampleRows : PathRows ℤ := ([12,14,26], [12,18,20,30], [8,20,22,30])
def firstInts : EdgeVector ℤ := ⟨4,10,2,13,3,2,2,2,1⟩
def secondInts : EdgeVector ℤ := ⟨6,10,4,12,2,2,1,1,1⟩
def uniqueInts : EdgeVector ℤ := ⟨16,14,18,22,2,10,3,4,1⟩
def uniqueRows : PathRows ℤ := ([21,51,65], [32,38,42,68], [25,47,55,57])

def admissibleOrders (data : PathRows ℤ) : List (PathRows ℤ) :=
  data.2.1.permutations.flatMap fun xz =>
    (data.2.2.permutations.filter fun yz => decide (residual xz yz)).flatMap fun yz =>
      (data.1.permutations.map fun xy => (xy, xz, yz)).filter fun rd =>
        (coordinates (twiceInverse rd)).all fun w => decide (0 ≤ w)

def rowMultisets {α : Type} (data : PathRows α) : Multiset α × Multiset α × Multiset α :=
  (data.1, data.2.1, data.2.2)

def castRows (data : PathRows ℤ) : PathRows ℝ :=
  (data.1.map Int.cast, data.2.1.map Int.cast, data.2.2.map Int.cast)

def edgeWeightNonnegative (w : WeightVector) : Prop := ∀ a ∈ coordinates w, 0 ≤ a

def totalWeight (w : WeightVector) : ℝ := (coordinates w).sum

def xyRoutes : List (List ℕ) := [[0,5,6,1], [0,5,3,4,6,1], [0,5,3,7,4,6,1]]
def xzRoutes : List (List ℕ) := [[0,5,3,7,2], [0,5,6,4,7,2], [0,5,3,4,7,2], [0,5,6,4,3,7,2]]
def yzRoutes : List (List ℕ) := [[1,6,4,7,2], [1,6,5,3,7,2], [1,6,4,3,7,2], [1,6,5,3,4,7,2]]

structure DiamondWeights where
  p : ℝ
  q : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  middle : ℝ

/-- The four route sums of a diamond with an attached stem at each port. -/
def diamondReadings (w : DiamondWeights) : List ℝ :=
  [w.p+w.a+w.c+w.q, w.p+w.b+w.d+w.q,
    w.p+w.a+w.middle+w.d+w.q, w.p+w.b+w.middle+w.c+w.q]

def diamondCost (w : DiamondWeights) : ℝ := w.p+w.q+w.a+w.b+w.c+w.d+w.middle

def diamondPositive (w : DiamondWeights) : Prop :=
  0 < w.p ∧ 0 < w.q ∧ 0 < w.a ∧ 0 < w.b ∧ 0 < w.c ∧ 0 < w.d ∧ 0 < w.middle

end WeightedPaths
