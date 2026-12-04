module
public import Mathlib
@[expose] public noncomputable section

namespace CoupledClusters

abbrev V := Sum ℕ ℕ
abbrev Arc := V × V
abbrev Triple := ℕ × ℕ × ℕ

def tips (X : Finset ℕ) : Finset V := X.image Sum.inl
structure Graph where
  vertices : Finset V
  arcs : Finset Arc
  root : V

def pre (A : Finset Arc) (v : V) := (A.filter fun e => e.2 = v).image Prod.fst
def post (A : Finset Arc) (v : V) := (A.filter fun e => e.1 = v).image Prod.snd

def net (G : Graph) (X : Finset ℕ) : Prop :=
  (∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
  tips X ⊆ G.vertices ∧ (∀ x, Sum.inl x ∈ G.vertices → x ∈ X) ∧
  G.root ∈ G.vertices ∧
  (∃ h : V → ℕ, ∀ e ∈ G.arcs, h e.1 < h e.2) ∧
  ∀ v ∈ G.vertices,
    let d := ((pre G.arcs v).card, (post G.arcs v).card)
    if X.card = 1 then v = G.root ∧ v ∈ tips X ∧ d = (0,0) else
    if v = G.root then v ∉ tips X ∧ d = (0,2) else
    if v ∈ tips X then d = (1,0) else d = (1,2) ∨ d = (2,1)

def rank (G : Graph) : ℕ := (G.arcs.card+1)-G.vertices.card
def tree (G : Graph) (X : Finset ℕ) : Prop := X.Nonempty ∧ net G X ∧ rank G = 0

def reaches (A : Finset Arc) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ A) u v

def relTriples (A : Finset Arc) (Y : Finset ℕ) : Finset Triple := by
  classical
  exact (Y ×ˢ (Y ×ˢ Y)).filter fun ⟨x,y,z⟩ => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∃ v, reaches A v (.inl x) ∧ reaches A v (.inl y) ∧ ¬ reaches A v (.inl z)

def switching (N : Graph) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (pre A v).card = 1


abbrev Row := Finset (Finset ℕ)
structure Profile where
  taxa : Finset ℕ
  rows : Finset Row

def Laminar (A B : Finset ℕ) : Prop := Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def good (P : Profile) : Prop := P.taxa.Nonempty ∧ P.rows.Nonempty ∧
  ∀ t ∈ P.rows, (∀ C ∈ t, C ⊆ P.taxa ∧ 2 ≤ C.card ∧ C ≠ P.taxa) ∧
    ∀ C ∈ t, ∀ D ∈ t, Laminar C D

def maximalRows (P : Profile) := P.rows.filter fun t => ¬ ∃ u ∈ P.rows, t ⊂ u
def coupled (P : Profile) := (maximalRows P).filter fun t => 2 ≤ t.card
def marks (P : Profile) := (maximalRows P).biUnion id
def anchors (P : Profile) := P.rows.filter fun t => t.card = P.taxa.card-2

def desc (A : Finset Arc) (X : Finset ℕ) (v : V) : Finset ℕ := by
  classical
  exact X.filter (fun x => reaches A v (.inl x))

def clades (N : Graph) (A : Finset Arc) (X : Finset ℕ) : Row := by
  classical
  exact (N.vertices.image (desc A X)).filter (fun C => 2 ≤ C.card ∧ C ≠ X)

def Displays (N : Graph) (X : Finset ℕ) (t : Row) : Prop :=
  ∃ A, switching N A ∧ t ⊆ clades N A X

def Feasible (P : Profile) (k : ℕ) : Prop :=
  ∃ N, net N P.taxa ∧ rank N ≤ k ∧ ∀ t ∈ P.rows, Displays N P.taxa t

def SeparatelyFeasible (P : Profile) (k : ℕ) : Prop :=
  ∃ N, net N P.taxa ∧ rank N ≤ k ∧ ∀ C ∈ marks P, Displays N P.taxa {C}

structure Template where
  rank : ℕ
  donor : ℕ → Bool → ℕ
  home : ℕ → ℕ
  choice : Row → ℕ → Bool

def slot (j : ℕ) (s : Bool) : V := .inr (2*j + if s then 1 else 0)
def selected (K : Template) (t : Row) (c j : ℕ) : Prop :=
  0 < j ∧ j ≤ K.rank ∧ K.donor j (K.choice t j) = c

def region (P : Profile) (K : Template) (t : Row) (c : ℕ) : Finset ℕ := by
  classical
  exact P.taxa.filter fun x => Relation.ReflTransGen (selected K t) c (K.home x)

def symbols (P : Profile) (K : Template) (c : ℕ) : Finset V :=
  tips (P.taxa.filter fun x => K.home x = c) ∪
  (((Finset.range (K.rank+1)).filter (fun j => 0 < j)).biUnion fun j =>
    ((Finset.univ : Finset Bool).filter fun s => K.donor j s = c).image (slot j))

def block (P : Profile) (K : Template) (t : Row) (c : ℕ) : V → Finset ℕ
  | .inl x => if x ∈ P.taxa ∧ K.home x = c then {x} else ∅
  | .inr a =>
    let j := a/2
    if 0 < j ∧ j ≤ K.rank ∧ K.donor j (K.choice t j) = c ∧ slot j (K.choice t j) = .inr a
    then region P K t j else ∅

def LocalTriple (P : Profile) (K : Template) (c : ℕ) (x y z : V) : Prop :=
  x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ ∃ t ∈ maximalRows P, ∃ C ∈ t,
    let b := block P K t c
    C ⊆ region P K t c ∧ (∀ s ∈ symbols P K c, Disjoint C (b s) ∨ b s ⊆ C) ∧
    (b x).Nonempty ∧ (b y).Nonempty ∧ (b z).Nonempty ∧
    b x ⊆ C ∧ b y ⊆ C ∧ Disjoint C (b z)

def CompatibleComponent (P : Profile) (K : Template) (c : ℕ) : Prop :=
  ∀ S : Finset V, S ⊆ symbols P K c → 2 ≤ S.card →
    ∃ U : Finset V, U ⊆ S ∧ U.Nonempty ∧ U ≠ S ∧
      ∀ a ∈ U, ∀ b ∈ S, b ∉ U → ∀ z ∈ S, ¬ LocalTriple P K c a b z

def TemplateOK (P : Profile) (K : Template) : Prop :=
  (∀ j, 0 < j → j ≤ K.rank → ∀ s, K.donor j s < j) ∧
  (∀ x ∈ P.taxa, K.home x ≤ K.rank) ∧
  (∀ c ≤ K.rank, (symbols P K c).Nonempty ∧ CompatibleComponent P K c) ∧
  ∀ t ∈ maximalRows P, ∀ C ∈ t, ∀ c ≤ K.rank, Laminar C (region P K t c)

structure Bags where
  count : ℕ
  bag : ℕ → Finset V
  parent : ℕ → ℕ

def WidthAtMost (verts : Finset V) (arcs : Finset Arc) (k : ℕ) : Prop :=
  ∃ B : Bags, 0 < B.count ∧ (∀ i < B.count, 0 < i → B.parent i < i) ∧
    (∀ i < B.count, B.bag i ⊆ verts ∧ (B.bag i).card ≤ k+1) ∧
    (∀ v ∈ verts, ∃ i < B.count, v ∈ B.bag i) ∧
    (∀ e ∈ arcs, ∃ i < B.count, e.1 ∈ B.bag i ∧ e.2 ∈ B.bag i) ∧
    ∀ i < B.count, ∀ j < i, B.bag i ∩ B.bag j ⊆ B.bag (B.parent i)


structure Host where
  trees : List Graph
  mark : Finset ℕ → ℕ × V
  reqID : Row → ℕ

def copyV (i : ℕ) : V → V
  | .inl x => .inl x
  | .inr a => .inr (2*Nat.pair i a)
def rowV (H : Host) (t : Row) : V := .inr (2*H.reqID t + 1)
def markV (H : Host) (C : Finset ℕ) : V := copyV (H.mark C).1 (H.mark C).2

def hostVertices (P : Profile) (H : Host) : Finset V :=
  (H.trees.zipIdx.map fun p => p.1.vertices.image (copyV p.2)).foldr (· ∪ ·) ∅ ∪
  (coupled P).image (rowV H)

def hostEdges (P : Profile) (H : Host) : Finset Arc :=
  (H.trees.zipIdx.map fun p => p.1.arcs.image fun e => (copyV p.2 e.1,copyV p.2 e.2)).foldr (· ∪ ·) ∅ ∪
  (coupled P).biUnion (fun t => t.image (fun C => (rowV H t, markV H C)))

def ValidHost (P : Profile) (k : ℕ) (H : Host) : Prop :=
  (∃ N, net N P.taxa ∧ rank N ≤ k ∧
    H.trees.length ≤ 2^k ∧ ∀ T ∈ H.trees,
      tree T P.taxa ∧ Displays N P.taxa (clades T T.arcs P.taxa)) ∧
  (∀ C ∈ marks P, ∃ T, H.trees[(H.mark C).1]? = some T ∧
    (H.mark C).2 ∈ T.vertices ∧ desc T.arcs P.taxa (H.mark C).2 = C) ∧
  Set.InjOn H.reqID (coupled P : Set Row)

def width (P : Profile) (H : Host) : ℕ := by
  classical
  exact if h : ∃ w, WidthAtMost (hostVertices P H) (hostEdges P H) w then Nat.find h else 0

/-- Binary, length-delimited, independent of numeric label magnitude. -/
def encNat (n : ℕ) : List Bool :=
  let ds := Nat.toDigits 2 n
  List.replicate ds.length true ++ [false] ++ ds.map (· == '1')
def encV : V → List Bool
  | .inl n => false :: encNat n
  | .inr n => true :: encNat n
def encList {α : Type} (f : α → List Bool) (xs : List α) : List Bool :=
  encNat xs.length ++ xs.flatMap f
def vKey : V → ℕ
  | .inl x => 2*x
  | .inr x => 2*x+1
def vList (U : Finset V) : List V := U.toList.mergeSort (fun v w => decide (vKey v ≤ vKey w))
def aList (A : Finset Arc) : List Arc := A.toList.mergeSort fun u v =>
  decide (Nat.pair (vKey u.1) (vKey u.2) ≤ Nat.pair (vKey v.1) (vKey v.2))

def encNums (xs : Finset ℕ) : List Bool := encList encNat (xs.toList.mergeSort (· ≤ ·))
def orderBits (xs : List (List Bool)) := xs.mergeSort fun a b =>
  decide (Encodable.encode a ≤ Encodable.encode b)
def encode (P : Profile) (k : ℕ) : List Bool :=
  encNat k ++ encNums P.taxa ++ encList id (orderBits (P.rows.toList.map fun t =>
    encList id (orderBits (t.toList.map encNums))))

inductive Action where
  | halt (answer : Bool)
  | step (next : ℕ) (symbol : Option Bool) (right : Bool)
structure Machine where
  states : ℕ
  run : ℕ → Option Bool → Action

def FiniteControl (M : Machine) : Prop :=
  0 < M.states ∧ ∀ q < M.states, ∀ s q' b d, M.run q s = .step q' b d → q' < M.states

def readOutput : List (Option Bool) → List Bool
  | [] => []
  | none :: _ => []
  | some b :: rest => b :: readOutput rest

def simulate (M : Machine) : ℕ → ℕ → List (Option Bool) → Option Bool → List (Option Bool) → Option (Bool × List Bool)
  | 0, _, _, _, _ => none
  | fuel+1, q, L, x, R =>
    match M.run q x with
    | .halt ans => some (ans,readOutput (x::R))
    | .step q' b true => simulate M fuel q' (b::L) (R.head?.join) (R.drop 1)
    | .step q' b false => simulate M fuel q' (L.drop 1) (L.head?.join) (b::R)

def encodeNet (N : Graph) : List Bool :=
  encV N.root ++ encList encV (vList N.vertices) ++ encList (fun e => encV e.1 ++ encV e.2) (aList N.arcs)

def FindsIn (M : Machine) (P : Profile) (k time : ℕ) : Prop :=
  let bits := (encode P k).map some
  ∃ ans out, simulate M time 0 [] bits.head?.join (bits.drop 1) = some (ans,out) ∧
    (ans = true ↔ Feasible P k) ∧ (ans = true →
      ∃ N, net N P.taxa ∧ (∀ t ∈ P.rows, Displays N P.taxa t) ∧ rank N ≤ k ∧
        (∀ r, Feasible P r → rank N ≤ r) ∧ out = encodeNet N)

def FPTBuild (parameter : Profile → ℕ → ℕ) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℕ) (c : ℕ), FiniteControl M ∧ Computable f ∧
  ∀ P k, good P → FindsIn M P k (f (parameter P k) * ((encode P k).length+1)^c)


def FPTOn (eligible : Profile → ℕ → Prop) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℕ) (c : ℕ), FiniteControl M ∧ Computable f ∧
  ∀ P k, good P → eligible P k → FindsIn M P k (f k * ((encode P k).length+1)^c)

open Finset
open scoped Classical

def copiedVertices (q : ℕ) (verts : Finset V) : Finset V :=
  (range q).biUnion (fun j => verts.image (copyV j))

def copiedArcs (q : ℕ) (arcs : Finset Arc) : Finset Arc :=
  (range q).biUnion (fun j => arcs.image (fun e => (copyV j e.1, copyV j e.2)))

def switchedFamilies (N : Graph) (X : Finset ℕ) : Finset Row :=
  (N.arcs.powerset.filter (switching N)).image (fun A => clades N A X)

end CoupledClusters

namespace CoupledClustersChallenge
open CoupledClusters Finset
open scoped Classical

theorem domination {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ Feasible { P with rows := maximalRows P } k := by
  sorry

theorem cluster_relaxation {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    SeparatelyFeasible P k := by
  sorry

theorem rank_eq_indegree_two {N : Graph} {X : Finset ℕ} (h : net N X) :
    rank N = (N.vertices.filter (fun v => (pre N.arcs v).card = 2)).card := by
  sorry

theorem switching_count {N : Graph} {X : Finset ℕ} (h : net N X) :
    (N.arcs.powerset.filter (switching N)).card ≤ 2 ^ rank N := by
  sorry

theorem width_copied {verts : Finset V} {arcs : Finset Arc} {w q : ℕ} (positive : 0 < q)
    (decomp : WidthAtMost verts arcs w) :
    WidthAtMost (copiedVertices q verts) (copiedArcs q arcs) (q * (w + 1) - 1) := by
  sorry

theorem width_add_requirements {verts special : Finset V} {arcs added : Finset Arc} {w : ℕ}
    (decomp : WidthAtMost verts arcs w)
    (ends : ∀ e ∈ added, e.1 ∈ special ∧ e.2 ∈ verts) :
    WidthAtMost (verts ∪ special) (arcs ∪ added) (w + special.card) := by
  sorry

theorem anchor_cap_of {P : Profile} {k : ℕ} (h : Feasible P k)
    (cap : ∀ N, net N P.taxa → ∀ A, switching N A →
      (clades N A P.taxa).card ≤ P.taxa.card - 2) :
    (anchors P).card ≤ 2 ^ k := by
  sorry

theorem residual_common_switching_of {P : Profile} {k : ℕ} (h : Feasible P k)
    (near : 2 ^ k - 1 ≤ (anchors P).card)
    (cap : ∀ N, net N P.taxa → ∀ A, switching N A →
      (clades N A P.taxa).card ≤ P.taxa.card - 2) :
    ∃ (N : Graph) (T : Row), net N P.taxa ∧ rank N ≤ k ∧
      (∀ t ∈ P.rows, Displays N P.taxa t) ∧
      (∀ t ∈ P.rows, (∀ u ∈ anchors P, ¬ t ⊆ u) → t ⊆ T) ∧
      (T = ∅ ∨ T ∈ switchedFamilies N P.taxa) := by
  sorry

end CoupledClustersChallenge
