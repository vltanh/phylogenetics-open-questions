module
public import Mathlib
public section

namespace TripletReflection

abbrev Taxa := Finset Nat
abbrev Arcs := Finset (Nat × Nat)
abbrev Triplet := Taxa × Nat
abbrev Profile := Finset Triplet

def WellFormed (X : Taxa) (T : Profile) : Prop :=
  ∀ t ∈ T, t.1 ⊆ X ∧ t.1.card = 3 ∧ t.2 ∈ t.1

def restrict (T : Profile) (B : Taxa) : Profile := T.filter (fun t => t.1 ⊆ B)

def connectedOn (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ E u v) a b

def uncut (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  S.Nonempty ∧ connectedOn E S ∧ ∀ x ∈ S, connectedOn E (S.erase x)

structure Network where
  vertices : Taxa
  arcs : Arcs
  root : Nat
  leaf : Nat → Nat

def parents (F : Arcs) (v : Nat) : Taxa := (F.filter (fun e => e.2 = v)).image Prod.fst
def children (F : Arcs) (v : Nat) : Taxa := (F.filter (fun e => e.1 = v)).image Prod.snd

def Network.legal (N : Network) (X : Taxa) : Prop :=
  X.Nonempty ∧ N.root ∈ N.vertices ∧ X.image N.leaf ⊆ N.vertices ∧
  Set.InjOn N.leaf (X : Set Nat) ∧
  (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices) ∧
  (∃ r : Nat → Nat, ∀ e ∈ N.arcs, r e.1 < r e.2) ∧
  ∀ v ∈ N.vertices,
    let deg := ((parents N.arcs v).card, (children N.arcs v).card)
    if v = N.root then deg = (0, if X.card = 1 then 0 else 2) ∧
      (v ∈ X.image N.leaf ↔ X.card = 1)
    else if v ∈ X.image N.leaf then deg = (1,0)
    else deg = (1,2) ∨ deg = (2,1)

def Network.levelAtMost (N : Network) (k : Nat) : Prop :=
  ∀ B ⊆ N.vertices, 3 ≤ B.card →
    uncut (fun u v => (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs) B →
    (B.filter (fun v => (parents N.arcs v).card = 2)).card ≤ k

def Network.switch (N : Network) (F : Arcs) : Prop :=
  F ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (parents F v).card = 1

def reachable (F : Arcs) := Relation.ReflTransGen (fun u v : Nat => (u,v) ∈ F)

def Network.displays (N : Network) (t : Triplet) : Prop :=
  ∃ F, N.switch F ∧ ∃ v ∈ N.vertices, ¬ reachable F v (N.leaf t.2) ∧
    ∀ x ∈ t.1, x ≠ t.2 → reachable F v (N.leaf x)

def Network.support (N : Network) (B : Taxa) : Prop :=
  uncut (fun u v => (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs) B

def Network.blob (N : Network) (B : Taxa) : Prop :=
  B ⊆ N.vertices ∧ 3 ≤ B.card ∧ N.support B ∧
  ∀ C ⊆ N.vertices, B ⊆ C → N.support C → C = B

def Reduced (N : Network) : Prop :=
  ∀ B, N.blob B → 3 ≤ (N.arcs.filter (fun e => e.1 ∈ B ∧ e.2 ∉ B)).card

noncomputable def displayed (X : Taxa) (N : Network) : Profile := by
  classical
  exact (X.powersetCard 3 ×ˢ X).filter (fun t => t.2 ∈ t.1 ∧ N.displays t)

def Reflect (X : Taxa) (T : Profile) : Prop :=
  ∃ N : Network, N.legal X ∧ displayed X N = T

def complete (X : Taxa) (T : Profile) : Prop :=
  WellFormed X T ∧ ∀ q ∈ X.powersetCard 3, ∃ x ∈ q, (q,x) ∈ T

def options (T : Profile) (q : Taxa) : Taxa := q.filter (fun x => (q,x) ∈ T)
def ambiguous (X : Taxa) (T : Profile) : Finset Taxa :=
  (X.powersetCard 3).filter (fun q => 2 ≤ (options T q).card)

def bound (X : Taxa) (T : Profile) : Nat :=
  X.card + 3*(T.card - (X.card.choose 3))

def stateBound (X : Taxa) (T : Profile) : Nat :=
  let W := bound X T
  (W+1)*2^((X.card.choose 3)*(11*(W+1))^3)

structure State where
  width : Nat
  rows : Taxa → Finset (List Nat)

def bitFor (q : Taxa) (x : Nat) : Nat :=
  if x ∈ q then 2^((q.sort (· ≤ ·)).idxOf x) else 0

def initial (X : Taxa) : State :=
  ⟨X.card, fun q => { (X.sort (· ≤ ·)).map (bitFor q) }⟩

def joined (a b : Nat) : Nat :=
  if a = 0 then b else if b = 0 then a else
  if a ||| b = 7 then 8 + Nat.log2 (if a = 1 ∨ a = 2 ∨ a = 4 then a else b)
  else a ||| b

def omit (row : List Nat) (indices : Taxa) : List Nat :=
  (row.zipIdx.filter (fun e => decide (e.2 ∉ indices))).map Prod.fst

def join (s : State) (i j : Nat) : State :=
  ⟨s.width-1, fun q => (s.rows q).image (fun row =>
    omit row {i,j} ++ [joined (row[i]?.getD 0) (row[j]?.getD 0)])⟩

def split (s : State) (i : Nat) : State :=
  ⟨s.width+1, fun q => (s.rows q).biUnion (fun row =>
    let keep := omit row {i}
    let a := row[i]?.getD 0
    {keep ++ [a,0], keep ++ [0,a]})⟩

def transition (W : Nat) (s t : State) : Prop :=
  (∃ i j : Nat, i < j ∧ j < s.width ∧ t = join s i j) ∨
  (s.width < W ∧ ∃ i < s.width, t = split s i)

def accepts (X : Taxa) (T : Profile) (s : State) : Prop :=
  s.width = 1 ∧ ∀ q ∈ X.powersetCard 3, ∀ x ∈ q,
    ((q,x) ∈ T ↔ [8+(q.sort (· ≤ ·)).idxOf x] ∈ s.rows q)

def cold (X : Taxa) (T : Profile) (d : Nat) : Prop :=
  d ∈ X ∧ ∀ q ∈ ambiguous X T, d ∉ q

def earlier (groups : List Taxa) (x : Nat) : Nat :=
  groups.findIdx (fun B => decide (x ∈ B))

def forced (groups : List Taxa) (q : Taxa) (x : Nat) : Prop :=
  ∃ y ∈ q, ∃ z ∈ q, y ≠ z ∧ x ≠ y ∧ x ≠ z ∧
    let a := earlier groups x
    let b := earlier groups y
    let c := earlier groups z
    (b = c ∧ a ≠ b) ∨ (a < b ∧ a < c)

def scaffold (X : Taxa) (T : Profile) (d : Nat) (groups : List Taxa) : Prop :=
  cold X T d ∧ groups.Pairwise Disjoint ∧ (∀ B ∈ groups, B.Nonempty) ∧
    groups.foldr (· ∪ ·) ∅ = X.erase d ∧
    ∀ q ∈ X.powersetCard 3, (∀ B ∈ groups, ¬ q ⊆ B) →
      ∀ x ∈ q, ((q,x) ∈ T ↔ forced groups q x)

def simplifyForest (T : Profile) (A B : List Taxa) : Prop :=
  ∃ left right : List Taxa, ∃ G : Taxa, A = left ++ [G] ++ right ∧
    ((G.card ≤ 2 ∧ B = left ++ right) ∨
     (∃ d groups, scaffold G (restrict T G) d groups ∧ B = left ++ groups ++ right))

end TripletReflection

namespace TripletReflectionChallenge
open TripletReflection

theorem reduced_iff (X : Taxa) (T : Profile) (hn : 2 ≤ X.card) :
    Reflect X T ↔ ∃ N : Network, N.legal X ∧ Reduced N ∧ displayed X N = T := by
  sorry

theorem frontier_recognition (X : Taxa) (T : Profile) (hn : 3 ≤ X.card)
    (hc : complete X T) :
    Reflect X T ↔ ∃ s, Relation.ReflTransGen (transition (bound X T)) (initial X) s ∧
      accepts X T s := by
  sorry

theorem bounded_witness (X : Taxa) (T : Profile) (hn : 3 ≤ X.card)
    (hc : complete X T) (h : Reflect X T) :
    ∃ N : Network, N.legal X ∧ Reduced N ∧ displayed X N = T ∧
      N.vertices.card ≤ X.card + stateBound X T := by
  sorry

theorem anchor_necessary (X : Taxa) (T : Profile) (d : Nat) (hn : 3 ≤ X.card)
    (hc : complete X T) (hd : cold X T d) (h : Reflect X T) :
    ∃ blocks, scaffold X T d blocks := by
  sorry

theorem anchor_iff (X : Taxa) (T : Profile) (d : Nat) (blocks : List Taxa)
    (hn : 3 ≤ X.card) (hc : complete X T) (hs : scaffold X T d blocks) :
    Reflect X T ↔ ∀ B ∈ blocks, Reflect B (restrict T B) := by
  sorry

theorem core_reduction (X : Taxa) (T : Profile) (hn : 3 ≤ X.card) (hc : complete X T) :
    (∃ L G d, Relation.ReflTransGen (simplifyForest T) [X] L ∧ G ∈ L ∧ 3 ≤ G.card ∧
      cold G (restrict T G) d ∧ (¬ ∃ blocks, scaffold G (restrict T G) d blocks) ∧
      ¬ Reflect X T) ∨
    (∃ L, Relation.ReflTransGen (simplifyForest T) [X] L ∧
      (∀ B ∈ L, 3 ≤ B.card ∧ ∀ x ∈ B, ¬ cold B (restrict T B) x) ∧
      (L.map Finset.card).sum ≤ 3*(ambiguous X T).card ∧
      (Reflect X T ↔ ∀ B ∈ L, Reflect B (restrict T B))) := by
  sorry

end TripletReflectionChallenge
