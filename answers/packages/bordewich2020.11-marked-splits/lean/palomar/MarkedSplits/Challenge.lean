module
public import Mathlib
public noncomputable section

namespace MarkedSplits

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
  rows : Fin 4 → Row

abbrev Forest := Finset (Finset V)
def plant : V := .inr 0

def good (P : Profile) : Prop := 2 ≤ P.taxa.card ∧ ∀ i,
  (P.rows i).card = P.taxa.card-2 ∧
  (∀ C ∈ P.rows i, C ⊆ P.taxa ∧ C ≠ P.taxa ∧ 2 ≤ C.card) ∧
  ∀ C ∈ P.rows i, ∀ D ∈ P.rows i, Disjoint C D ∨ C ⊆ D ∨ D ⊆ C

def desc (A : Finset Arc) (X : Finset ℕ) (v : V) : Finset ℕ := by
  classical
  exact X.filter fun x => reaches A v (.inl x)

def clades (N : Graph) (A : Finset Arc) (X : Finset ℕ) : Row := by
  classical
  exact (N.vertices.image (desc A X)).filter fun C => 2 ≤ C.card ∧ C ≠ X

def feasibleWitness (N : Graph) (P : Profile) (k : ℕ) := net N P.taxa ∧ rank N ≤ k ∧
  ∀ i, ∃ A, switching N A ∧ clades N A P.taxa = P.rows i

structure Coloured where
  G : Graph
  paths : Fin 4 → Finset Arc

def compact (P : Profile) (H : Coloured) : Prop :=
  let G := H.G
  G.root ∈ G.vertices ∧ G.root ∉ tips P.taxa ∧ tips P.taxa ⊆ G.vertices ∧
  (∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
  (∃ h : V → ℕ, ∀ e ∈ G.arcs, h e.1 < h e.2) ∧
  (∀ v ∈ G.vertices,
    (if v = G.root then (pre G.arcs v).card = 0 else 1 ≤ (pre G.arcs v).card) ∧
    (post G.arcs v).card = (if v = G.root then 1 else if v ∈ tips P.taxa then 0 else 2)) ∧
  (∀ e ∈ G.arcs, ∃ i, e ∈ H.paths i) ∧ ∀ i,
    let A := H.paths i
    A ⊆ G.arcs ∧
    (∀ x ∈ P.taxa, reaches A G.root (.inl x)) ∧
    (∀ e ∈ A, (pre A e.2).card = 1 ∧ reaches A G.root e.1 ∧ ∃ x ∈ P.taxa, reaches A e.2 (.inl x)) ∧
    clades G A P.taxa = P.rows i

def hidden (H : Coloured) : Finset V := by
  classical
  exact H.G.vertices.filter fun v =>
    (post H.G.arcs v).card = 2 ∧ ∀ i, (post (H.paths i) v).card < 2

def fullyVisited (H : Coloured) : Prop := ∀ v ∈ hidden H, ∀ i, (post (H.paths i) v).Nonempty

def WidthLE (H : Coloured) (w : ℕ) : Prop := ∀ i (S : Finset V), S ⊆ hidden H →
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ reaches (H.paths i) u v) → S.card ≤ w

def undirected (A : Finset Arc) (a b : V) : Prop :=
  Relation.ReflTransGen (fun u v => (u,v) ∈ A ∨ (v,u) ∈ A) a b

def labelVertex (G : Graph) : V → V
  | .inl x => .inl x
  | .inr _ => G.root

def deletionForest (H : Coloured) (X : Finset ℕ) : Forest := by
  classical
  let Y := insert plant (tips X)
  let A := H.G.arcs.filter (fun e => (pre H.G.arcs e.2).card ≤ 1)
  exact Y.image (fun a => Y.filter fun b => undirected A (labelVertex H.G a) (labelVertex H.G b))

def restrictForest (F : Forest) (X : Finset ℕ) : Forest :=
  (F.image (fun C => C ∩ insert plant (tips X))).filter Finset.Nonempty

def agrees (P Q : Profile) (H : Coloured) : Prop :=
  P.taxa ⊆ Q.taxa ∧ ∀ i, clades H.G (H.paths i) P.taxa = P.rows i

def onHull (G : Graph) (A : Finset Arc) (C : Finset V) (v : V) : Prop :=
  ∃ a ∈ C, labelVertex G a = v ∨ ∃ b ∈ C,
    ¬ undirected (A.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v)) (labelVertex G a) (labelVertex G b)

structure Query where
  P : Profile
  F : Forest
  k : ℕ
  s : ℕ
  w : ℕ

def promise (q : Query) (full : Bool) : Prop := ∃ H,
  compact q.P H ∧ rank H.G ≤ q.k ∧ deletionForest H q.P.taxa = q.F ∧
    (hidden H).card ≤ q.s ∧ (full = true → fullyVisited H ∧ WidthLE H q.w)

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

def encode (q : Query) : List Bool :=
  encNat q.k ++ encNat q.s ++ encNat q.w ++ encNums q.P.taxa ++
  encList id (List.ofFn fun i => encList id (orderBits ((q.P.rows i).toList.map encNums))) ++
  encList id (orderBits (q.F.toList.map fun c => encList encV (vList c)))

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


/-- A rejecting answer is conclusive only when the appropriate promise holds on positive instances.
The caller iterates over the deletion-forest candidates on a reduced input. -/
def BoundedSearch (full : Bool) (exponent : Query → ℕ) : Prop :=
  ∃ (M : Machine) (c : ℕ), FiniteControl M ∧ ∀ q, good q.P →
    q.P.taxa.card ≤ 20*(q.k+1)^2 → q.F.card ≤ q.k+1 →
    let bits := (encode q).map some
    let time := 2^(c * (exponent q + 1)) * (bits.length+1)^c
    ∃ ans out, simulate M time 0 [] bits.head?.join (bits.drop 1) = some (ans,out) ∧
      (ans = true → ∃ N, feasibleWitness N q.P q.k ∧ out = encodeNet N) ∧
      (promise q full → ans = true)

end MarkedSplits

namespace MarkedSplitsChallenge
open MarkedSplits

theorem mark_invisible {P : Profile} {H : Coloured} (hp : good P) (hc : compact P H) :
    ∃ Q J, good Q ∧ compact Q J ∧ agrees P Q J ∧
      (Q.taxa \ P.taxa).card = (hidden H).card ∧ rank J.G = rank H.G ∧
      hidden J = ∅ ∧ restrictForest (deletionForest J Q.taxa) P.taxa = deletionForest H P.taxa := by
  sorry

theorem hidden_cap {P : Profile} {H : Coloured} (hp : good P) (hc : compact P H) :
    (hidden H).card ≤ 2 * rank H.G := by
  sorry

theorem augmented_forest_list :
    ∃ c : ℕ, ∀ (P Q : Profile) (F : Forest) (k j : ℕ), good P → good Q →
    P.taxa ⊆ Q.taxa → (Q.taxa \ P.taxa).card = j → F.card ≤ k+1 →
    ∃ L : Finset Forest, L.card ≤ 2^(c*(k+j+1)) ∧
      ∀ J, compact Q J → agrees P Q J → rank J.G ≤ k →
        restrictForest (deletionForest J Q.taxa) P.taxa = F → deletionForest J Q.taxa ∈ L := by
  sorry

theorem small_split_search : BoundedSearch false (fun q => q.k + q.s*(Nat.log2 (q.k+2)+1)) := by
  sorry

theorem outside_hull {P : Profile} {H : Coloured} {v : V} {C : Finset V} (i : Fin 4)
    (hp : good P) (hc : compact P H) (hv : v ∈ hidden H)
    (hi : (post (H.paths i) v).Nonempty) (hC : C ∈ deletionForest H P.taxa) :
    ¬ onHull H.G (H.paths i) C v := by
  sorry

theorem bounded_width_search : BoundedSearch true (fun q => q.k + q.s*(Nat.log2 (q.w+1)+1)) := by
  sorry

end MarkedSplitsChallenge
