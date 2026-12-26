module
public import Mathlib
@[expose] public noncomputable section

namespace CherryDeficit

inductive Tree where
  | leaf (x : ℕ)
  | fork (left right : Tree)
  deriving DecidableEq

def labels : Tree → List ℕ
  | .leaf x => [x]
  | .fork a b => labels a ++ labels b

def On (X : Finset ℕ) (t : Tree) : Prop := (labels t).Nodup ∧ (labels t).toFinset = X

inductive Iso : Tree → Tree → Prop
  | leaf (x) : Iso (.leaf x) (.leaf x)
  | fork {a b c d} : Iso a c → Iso b d → Iso (.fork a b) (.fork c d)
  | swap {a b c d} : Iso a d → Iso b c → Iso (.fork a b) (.fork c d)

abbrev Edge := ℕ × ℕ
def edge (x y : ℕ) : Edge := (min x y, max x y)
def cherries : Tree → Finset Edge
  | .leaf _ => ∅
  | .fork (.leaf x) (.leaf y) => {edge x y}
  | .fork a b => cherries a ∪ cherries b

def needs (P : List Tree) : Finset Edge := (P.map cherries).foldr (· ∪ ·) ∅

def SimpleOn (X : Finset ℕ) (F : Finset Edge) : Prop :=
  ∀ e ∈ F, e.1 < e.2 ∧ e.1 ∈ X ∧ e.2 ∈ X

def Degenerate (X : Finset ℕ) (F : Finset Edge) : Prop :=
  ∃ o : List ℕ, o.Nodup ∧ o.toFinset = X ∧ ∀ x ∈ X,
    (X.filter fun y => edge x y ∈ F ∧ o.idxOf y < o.idxOf x).card ≤ 2

structure Network where
  verts : Finset ℕ
  arcs : Finset Edge
  root : ℕ

def before (A : Finset Edge) (v : ℕ) : Finset ℕ := (A.filter fun a => a.2 = v).image Prod.fst
def after (A : Finset Edge) (v : ℕ) : Finset ℕ := (A.filter fun a => a.1 = v).image Prod.snd

def TreeChild (X : Finset ℕ) (N : Network) : Prop :=
  X ⊆ N.verts ∧ N.root ∈ N.verts ∧ N.root ∉ X ∧
  (∀ a ∈ N.arcs, a.1 ∈ N.verts ∧ a.2 ∈ N.verts) ∧
  (∃ h : ℕ → ℕ, ∀ a ∈ N.arcs, h a.1 < h a.2) ∧
  (∀ v ∈ N.verts,
    let deg := ((before N.arcs v).card, (after N.arcs v).card)
    if v = N.root then deg = (0,2) else if v ∈ X then deg = (1,0)
    else deg = (1,2) ∨ deg = (2,1)) ∧
  ∀ v ∈ N.verts, v ∉ X → ∃ w ∈ after N.arcs v, (before N.arcs w).card = 1

def Switching (N : Network) (A : Finset Edge) : Prop :=
  A ⊆ N.arcs ∧ ∀ v ∈ N.verts, v ≠ N.root → (before A v).card = 1

inductive Reads (X : Finset ℕ) (A : Finset Edge) : ℕ → Tree → Prop
  | leaf (x) : x ∈ X → after A x = ∅ → Reads X A x (.leaf x)
  | unary {v w t} : after A v = {w} → Reads X A w t → Reads X A v t
  | fork {v w z t u} : w ≠ z → after A v = {w,z} →
      Reads X A w t → Reads X A z u → Reads X A v (.fork t u)

def Displays (X : Finset ℕ) (N : Network) (t : Tree) : Prop :=
  ∃ A, Switching N A ∧ Reads X A N.root t

def CoDisplay (X : Finset ℕ) (P : List Tree) : Prop :=
  ∃ N, TreeChild X N ∧ ∀ t ∈ P, Displays X N t

def Covered (X : Finset ℕ) (F : Finset Edge) : Prop :=
  ∃ N, TreeChild X N ∧ ∀ e ∈ F, ∃ t, Displays X N t ∧ e ∈ cherries t

structure Diagram where
  order : List ℕ
  slots : ℕ → List ℕ

def Valid (X : Finset ℕ) (D : Diagram) : Prop :=
  D.order.Nodup ∧ D.order.toFinset = X ∧
  (∀ u ∈ X, ∀ v ∈ D.slots u, v ∈ X ∧ D.order.idxOf u < D.order.idxOf v) ∧
  ∀ v ∈ X, (∑ u ∈ X, (D.slots u).count v) = if D.order.head? = some v then 0 else 2

/-- The choice at a receiving taxon is its donor and zero-based slot number. -/
def treeOf (D : Diagram) (choice : ℕ → Edge) : ℕ → ℕ → Tree
  | 0, u => .leaf u
  | h+1, u => (D.slots u).zipIdx.foldr (fun (p : ℕ × ℕ) t =>
      if choice p.1 = (u,p.2) then .fork t (treeOf D choice h p.1) else t) (.leaf u)

def DiagramDisplays (D : Diagram) (t : Tree) : Prop :=
  ∃ root, D.order.head? = some root ∧ ∃ f : ℕ → Edge,
    (∀ v ∈ D.order, v ≠ root → (D.slots (f v).1)[(f v).2]? = some v ∧ (f v).1 ∈ D.order) ∧
    Iso (treeOf D f D.order.length root) t

def anchor (o : List ℕ) : Tree → ℕ
  | .leaf x => x
  | .fork a b => if o.idxOf (anchor o a) ≤ o.idxOf (anchor o b) then anchor o a else anchor o b

def forkLabels (o : List ℕ) : Tree → List Edge
  | .leaf _ => []
  | .fork a b =>
    let x := anchor o a
    let y := anchor o b
    (if o.idxOf x < o.idxOf y then (x,y) else (y,x)) :: (forkLabels o a ++ forkLabels o b)

def row (o : List ℕ) (t : Tree) (x : ℕ) : List ℕ :=
  ((forkLabels o t).filter fun e => e.1 == x).map Prod.snd

def Matches (D : Diagram) (t : Tree) : Prop :=
  ∀ u ∈ D.order, (row D.order t u).Sublist (D.slots u)

def diagramEdges (D : Diagram) : List Edge :=
  D.order.flatMap fun u => (D.slots u).map (edge u)

def Candidate (X : Finset ℕ) (P : List Tree) (D : Diagram) (extra : List Edge) : Prop :=
  Valid X D ∧ (diagramEdges D).Perm ((needs P).toList ++ extra) ∧
  (∀ t ∈ P, Matches D t)

/-- A certificate for the slot-stage algorithm. Each private occurrence of a
double symbol has an odd slot stage, and singletons occupy even, ordered gaps. -/
def StageWitness (words : List (List ℕ)) (slots : List ℕ) : Prop :=
  ∃ (special singles : List ℕ) (level : ℕ → ℕ) (stage : ℕ → ℕ → ℕ),
    special.Perm (slots.filter fun v => slots.count v == 2) ∧
    singles.Perm (slots.filter fun v => slots.count v == 1) ∧
    (∀ v ∈ singles, level v ≤ special.length) ∧
    ∀ i (hi : i < words.length), ∀ j (hj : j < words[i].length),
      let v := words[i][j]
      (if slots.count v = 1 then stage i j = 2 * level v else
        ∃ k, (special[k]? = some v) ∧ stage i j = 2*k+1) ∧
      ∀ k (hk : k < words[i].length), j < k →
        stage i j < stage i k ∨ (stage i j = stage i k ∧ slots.count v = 1 ∧
          slots.count words[i][k] = 1 ∧ singles.idxOf v < singles.idxOf words[i][k])

def twoAcyclic {ι : Type} (E : ι → ι → Prop) :=
  ∃ (c : ι → Bool) (r : ι → ℤ), ∀ i j, E i j → c i = c j → r i < r j

abbrev Formula (V C : Type) := C → Fin 3 → V × Bool

def sat {V C : Type} (f : Formula V C) :=
  ∃ w : V → Bool, ∀ k, ∃ i, w (f k i).1 = (f k i).2

abbrev Hub (V : Type) := Option V × Bool
abbrev Node (V C : Type) := Hub V ⊕ C × Fin 4

def negHub {V : Type} (h : Hub V) : Hub V := (h.1,!h.2)

def literal {V C : Type} (f : Formula V C) (k : C) : Fin 4 → Hub V :=
  Fin.cases (none,true) fun j => (some (f k j).1,(f k j).2)

def circuit {V C : Type} (f : Formula V C) : Node V C → Node V C → Prop
  | .inl h, .inl g => g = negHub h
  | .inl h, .inr (k,i) | .inr (k,i), .inl h => h = negHub (literal f k i)
  | .inr (k,i), .inr (l,j) => k = l ∧ j = i+1

open CherryDeficit.Tree List
variable {ι : Type} [Fintype ι]

def left (i : ι) := 2*(Fintype.equivFin ι i).val + 2
def right (i : ι) := left i + 1

def pairTree (i : ι) := fork (leaf (left i)) (leaf (right i))

def pendants : List ι → Tree
  | [] => leaf 1
  | i :: l => fork (pendants l) (pairTree i)

def joined (i : ι) := fork (leaf 0) (pairTree i)

def apart (i : ι) := fork (fork (leaf 0) (leaf (right i))) (leaf (left i))

def arrow (i j : ι) :=
  fork (fork (fork (leaf 0) (leaf (right i))) (pairTree j)) (leaf (left i))

def taxa (ι : Type) [Fintype ι] : Finset ℕ :=
  insert 0 (insert 1 ((Finset.univ.image (left (ι:=ι))) ∪ (Finset.univ.image (right (ι:=ι)))))

abbrev Copy (ι : Type) := Fin 4 × ι

def parallel (E : ι → ι → Prop) (i j : Copy ι) := i.1 = j.1 ∧ E i.2 j.2

def indices (ι : Type) [Fintype ι] := (Finset.univ : Finset ι).toList

open Classical in
def displayTest (E : ι → ι → Prop) (D : Diagram) :=
  Matches D (fork (.leaf 0) (pendants (indices ι))) ∧
  (∀ i : ι, Matches D (fork (joined i) (pendants ((indices ι).erase i))) ∧
    Matches D (fork (apart i) (pendants ((indices ι).erase i)))) ∧
  ∀ i j, E i j → Matches D (fork (arrow i j) (pendants (((indices ι).erase i).erase j)))

open Classical in
def tests (E : ι → ι → Prop) : Finset Tree :=
  insert (fork (leaf 0) (pendants (indices ι))) (Finset.univ.biUnion fun i =>
    let t := (indices ι).erase i
    insert (fork (joined i) (pendants t))
      (insert (fork (apart i) (pendants t))
        ((Finset.univ.filter (E i)).image fun j => fork (arrow i j) (pendants (t.erase j)))))

end CherryDeficit

namespace CherryDeficitChallenge
open CherryDeficit

theorem normalize {X : Finset ℕ} (hn : 2 ≤ X.card) {N : Network} (hN : TreeChild X N) :
    ∃ D, Valid X D ∧ ∀ t, Displays X N t → DiagramDisplays D t := by
  sorry

theorem expand {X : Finset ℕ} (hn : 2 ≤ X.card) {D : Diagram} (hD : Valid X D) :
    ∃ N, TreeChild X N ∧ ∀ t, DiagramDisplays D t ↔ Displays X N t := by
  sorry

theorem cherry_criterion {X : Finset ℕ} {F : Finset Edge}
    (hn : 2 ≤ X.card) (hF : SimpleOn X F) : Covered X F ↔ Degenerate X F := by
  sorry

theorem cherry_count {X : Finset ℕ} {F : Finset Edge}
    (hn : 2 ≤ X.card) (hF : SimpleOn X F) (h : Covered X F) :
    F.card ≤ 2*X.card-3 := by
  sorry

theorem lineage_iff {X : Finset ℕ} {D : Diagram} {t : Tree}
    (hn : 2 ≤ X.card) (hD : Valid X D) (ht : On X t) :
    DiagramDisplays D t ↔ Matches D t := by
  sorry

theorem stage_iff (words : List (List ℕ)) (slots : List ℕ)
    (hwords : ∀ w ∈ words, w.Nodup) (hc : ∀ v ∈ slots, slots.count v ≤ 2) :
    StageWitness words slots ↔ ∃ s, s.Perm slots ∧ ∀ w ∈ words, w.Sublist s := by
  sorry

theorem orientation_unique {X : Finset ℕ} {D E : Diagram} (hD : Valid X D) (hE : Valid X E)
    (hroot : D.order.head? = E.order.head?) (h : (diagramEdges D).Perm (diagramEdges E)) :
    ∀ u ∈ X, ∀ v ∈ X, (D.slots u).count v = (E.slots u).count v := by
  sorry

theorem deficit_iff {X : Finset ℕ} {P : List Tree}
    (hn : 2 ≤ X.card) (ht : ∀ t ∈ P, On X t) :
    CoDisplay X P ↔ ∃ (extra : List Edge) (D : Diagram),
      extra.length = 2*(X.card-1) - (needs P).card ∧ Candidate X P D extra := by
  sorry

theorem completion_count (pairs d : ℕ) (hp : 0 < pairs) :
    Nat.multichoose pairs (d+1) = Nat.choose (pairs+d) (d+1) := by
  sorry

theorem display_on {X : Finset ℕ} {N : Network} {t : Tree} (h : TreeChild X N) (ht : Displays X N t) : On X t := by sorry

theorem co_rows {X : Finset ℕ} (hn : 2 ≤ X.card) {P : List Tree} (ht : ∀ t ∈ P, On X t) :
    CoDisplay X P ↔ ∃ D, Valid X D ∧ ∀ t ∈ P, Matches D t := by sorry

theorem circuit_iff {V C : Type} (f : Formula V C) : sat f ↔ twoAcyclic (circuit f) := by sorry

theorem diagram_reduction {ι : Type} [Fintype ι] (E : ι → ι → Prop) :
    twoAcyclic E ↔ ∃ D, Valid (taxa (Copy ι)) D ∧ ∀ t ∈ tests (parallel E), Matches D t := by sorry

theorem binary_reduction {V C : Type} [Fintype V] [Fintype C] (f : Formula V C) :
    let X := taxa (Copy (Node V C))
    let U := tests (parallel (circuit f))
    3 ≤ U.card ∧ (∀ t ∈ U, On X t) ∧ (sat f ↔ CoDisplay X U.toList) := by sorry

theorem output_bounds {ι : Type} [Fintype ι] (E : ι → ι → Prop) :
    (taxa ι).card ≤ 2 + 2*Fintype.card ι ∧
    (tests E).card ≤ 1 + Fintype.card ι * (2 + Fintype.card ι) := by sorry

end CherryDeficitChallenge
