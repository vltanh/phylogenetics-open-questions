module
public import Mathlib
public noncomputable section

namespace WeightedPaths

abbrev Taxa := Finset ℕ
abbrev System := Finset Taxa

structure Graph (n : ℕ) where
  verts : Finset ℕ
  edges : Finset (ℕ × ℕ)
  lab : Fin n → ℕ

def adj {n} (G : Graph n) (a b : ℕ) : Prop := (a,b) ∈ G.edges ∨ (b,a) ∈ G.edges

def nbr {n} (G : Graph n) (v : ℕ) : Finset ℕ := by
  classical
  exact G.verts.filter (adj G v)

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

structure WeightVector where
  l : ℝ
  m : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
  q : ℝ
  h : ℝ

def theta (v : WeightVector) : Weighted 3 :=
  let E : Finset (ℕ × ℕ) := {(3,5),(5,6),(6,4),(3,7),(7,4),(3,4),(0,5),(1,6),(2,7)}
  let weight : ℕ × ℕ → ℝ := fun e =>
    match e with
    | (3,5) => v.l | (5,6) => v.m | (6,4) => v.r
    | (3,7) => v.a | (7,4) => v.b | (3,4) => v.c
    | (0,5) => v.p | (1,6) => v.q | (2,7) => v.h | _ => 0
  ⟨⟨Finset.range 8,E,Fin.val⟩,weight⟩

def example : Table 3 := fun i j =>
  if i=0 ∧ j=1 then {12,14,26} else if i=0 ∧ j=2 then {12,18,20,30} else {8,20,22,30}

def first : Weighted 3 := theta ⟨4,10,2,13,3,2,2,2,1⟩
def second : Weighted 3 := theta ⟨6,10,4,12,2,2,1,1,1⟩

def diamondData (L d : ℝ) : Table 2 := fun _ _ => {L,L,L+d,L+d}

def uniqueCenter : WeightVector := ⟨16,14,18,22,2,10,3,4,1⟩
def multipleCenter : WeightVector := ⟨4,10,2,13,3,2,2,2,1⟩

def coordinates (w : WeightVector) : List ℝ := [w.l,w.m,w.r,w.a,w.b,w.c,w.p,w.q,w.h]
def nearCenter (u v : WeightVector) : Prop :=
  ∀ ab ∈ (coordinates u).zip (coordinates v), |ab.1-ab.2|<1/100

def dataAt (v : WeightVector) : Table 3 := fun i j =>
  (routes (theta v).graph i j).val.map (lengthOf (theta v))

end WeightedPaths

namespace WeightedPathsChallenge
open WeightedPaths Filter

theorem three_port_forced {G : Graph 3} (hb : binary G) (hk : bounded G 2)
    (hxy : (routes G 0 1).card=3) (hxz : (routes G 0 2).card=4)
    (hyz : (routes G 1 2).card=4) : isomorphic G first.graph := by
  sorry

theorem two_positive_optima : optimal example first ∧ optimal example second ∧
    cost first=39 ∧ cost second=39 ∧ ¬weightedIso first second := by
  sorry

theorem exact_fibre {G : Weighted 3} (h : realizes G example) :
    weightedIso G first ∨ weightedIso G second := by
  sorry

theorem cherry_family {n : ℕ} (hn : 3≤n) :
    ∃ (D : Table n) (F H : Weighted n), optimal D F ∧ optimal D H ∧
      cost F=39+2*((n-3 : ℕ) : ℝ) ∧ ¬weightedIso F H ∧
      ∀ G, realizes G D → weightedIso G F ∨ weightedIso G H := by
  sorry

theorem strict_diamond_improvement {L d : ℝ} (hL : 0<L) (hd : 0<d) {F : Weighted 2}
    (hF : realizes F (diamondData L d)) :
    ∃ H, realizes H (diamondData L d) ∧ cost H<cost F := by
  sorry

theorem diamond_infimum {L d : ℝ} (hL : 0<L) (hd : 0<d) :
    (∀ F, realizes F (diamondData L d) → L+d<cost F) ∧
    ∀ ε : ℝ, 0<ε → ∃ F, realizes F (diamondData L d) ∧ cost F<L+d+ε := by
  sorry

theorem topology_bound {n P : ℕ} {G : Graph n} (hg : binary G) (hk : bounded G 2)
    (hp : ∀ i j, i<j → (routes G i j).card≤P) :
    G.verts.card≤(6*n-10)+4*(2*n-3)*Nat.log 4 P := by
  sorry

theorem face_support {m : ℕ} (S : Finset (Fin m → ℝ)) (hn : S.Nonempty)
    (hv : ∀ v ∈ S, ∀ i, 0≤v i) :
    (∀ i, ∃ v ∈ S, 0<v i) ↔
    ∃ w : (Fin m → ℝ) → ℝ, (∀ v ∈ S, 0≤w v) ∧
      (∑ v ∈ S, w v)=1 ∧ ∀ i, 0<∑ v ∈ S, w v*v i := by
  sorry

theorem unique_cube {v : WeightVector} (hv : nearCenter v uniqueCenter) :
    optimal (dataAt v) (theta v) ∧ ∀ F, realizes F (dataAt v) → weightedIso F (theta v) := by
  sorry

theorem multiple_cube {v : WeightVector} (hv : nearCenter v multipleCenter) :
    ∃ H : Weighted 3, optimal (dataAt v) (theta v) ∧ optimal (dataAt v) H ∧
      ¬weightedIso (theta v) H ∧ ∀ F, realizes F (dataAt v) → weightedIso F (theta v) ∨ weightedIso F H := by
  sorry

end WeightedPathsChallenge
