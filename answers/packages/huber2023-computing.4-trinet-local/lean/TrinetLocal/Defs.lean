module
public import Mathlib
@[expose] public noncomputable section

namespace TrinetLocal

abbrev Taxa := Finset ℕ
abbrev Edges := Finset (ℕ × ℕ)

structure Net where
  verts : Finset ℕ
  edges : Edges
  root : ℕ
  labels : Finset (ℕ × ℕ) -- taxon,vertex
deriving DecidableEq

def taxa (N : Net) := N.labels.image Prod.fst
def children (N : Net) (v : ℕ) := (N.edges.filter (fun e => e.1=v)).image Prod.snd
def parents (N : Net) (v : ℕ) := (N.edges.filter (fun e => e.2=v)).image Prod.fst
def reach (N : Net) := Relation.ReflTransGen (fun a b => (a,b) ∈ N.edges)
def rank (N : Net) := (N.verts.filter (fun v => (parents N v).card=2)).card

def ends (F : Edges) := F.image Prod.fst ∪ F.image Prod.snd
def unordered (e : ℕ × ℕ) := (min e.1 e.2,max e.1 e.2)
def cycle (N : Net) (F : Edges) : Prop :=
  F.Nonempty ∧ F ⊆ N.edges.image unordered ∧
  (∀ x ∈ ends F, (F.filter (fun e => e.1=x ∨ e.2=x)).card=2) ∧
  ∀ x ∈ ends F, ∀ y ∈ ends F,
    Relation.ReflTransGen (fun a b => (a,b) ∈ F ∨ (b,a) ∈ F) x y

def valid (X : Taxa) (N : Net) : Prop :=
  X.Nonempty ∧ taxa N=X ∧ N.root ∈ N.verts ∧ ends N.edges ⊆ N.verts ∧
  (∃ h : ℕ → ℕ, ∀ e ∈ N.edges, h e.1 < h e.2) ∧ parents N N.root=∅ ∧
  (∀ v ∈ N.verts, reach N N.root v) ∧
  (∀ x ∈ X, ∃! v, (x,v) ∈ N.labels) ∧
  (∀ e ∈ N.labels, e.2 ∈ N.verts ∧ children N e.2=∅) ∧
  (∀ v ∈ N.verts, children N v=∅ → ∃! x, (x,v) ∈ N.labels) ∧
  (∀ v ∈ N.verts, v≠N.root →
    ((parents N v).card=1 ∧ (children N v).card≠1 ∨
     (parents N v).card=2 ∧ (children N v).card=1 ∧
       ∀ w ∈ children N v, (parents N w).card=1)) ∧
  (children N N.root).card≠1 ∧
  ∀ A B, cycle N A → cycle N B → A≠B → ((ends A) ∩ (ends B)).card≤1

def iso (A B : Net) : Prop :=
  ∃ f g : ℕ → ℕ, A.verts.image f=B.verts ∧ B.verts.image g=A.verts ∧
    (∀ v ∈ A.verts, g (f v)=v) ∧ (∀ w ∈ B.verts, f (g w)=w) ∧
    f A.root=B.root ∧ A.edges.image (fun e => (f e.1,f e.2))=B.edges ∧
    A.labels.image (fun e => (e.1,f e.2))=B.labels

def dominates (N : Net) (v x : ℕ) : Prop :=
  ∀ l, (x,l) ∈ N.labels → v=N.root ∨ v=l ∨
    ¬ Relation.ReflTransGen (fun a b => (a,b) ∈ N.edges ∧ a≠v ∧ b≠v) N.root l

def stable (N : Net) (Y : Taxa) (v : ℕ) : Prop := v ∈ N.verts ∧ ∀ x ∈ Y, dominates N v x

def crop (N : Net) (v : ℕ) (Y : Taxa) : Net := by
  classical
  let W := N.verts.filter (fun w => reach N v w ∧ ∃ e ∈ N.labels, e.1 ∈ Y ∧ reach N w e.2)
  exact ⟨W,N.edges.filter (fun e => e.1 ∈ W ∧ e.2 ∈ W),v,N.labels.filter (fun e => e.1 ∈ Y)⟩

def suppress (N M : Net) : Prop :=
  (∃ p v q, v≠N.root ∧ parents N v={p} ∧ children N v={q} ∧
    M=⟨N.verts.erase v,insert (p,q) (N.edges.filter (fun e => e.1≠v ∧ e.2≠v)),N.root,N.labels⟩) ∨
  (∃ q, children N N.root={q} ∧
    M=⟨N.verts.erase N.root,N.edges.filter (fun e => e.1≠N.root),q,N.labels⟩)

def restriction (N : Net) (Y : Taxa) (M : Net) : Prop :=
  Y ⊆ taxa N ∧ valid Y M ∧ ∃ v, stable N Y v ∧ (∀ a, stable N Y a → reach N a v) ∧
    ∃ R, Relation.ReflTransGen suppress (crop N v Y) R ∧ iso R M

def star (N : Net) : Prop := ∀ e ∈ N.edges, e.1=N.root

def profile (X : Taxa) (C : List Net) : Prop := C≠[] ∧ ∀ N ∈ C, valid X N
def triples (X : Taxa) := X.powersetCard 3

def shared (C : List Net) (Y : Taxa) (t : Net) : Prop :=
  ∀ N ∈ C, restriction N Y t

def lock (X : Taxa) (C : List Net) (Y : Taxa) (t : Net) : Prop :=
  Y ∈ triples X ∧ shared C Y t ∧ ¬star t

def containsLocks (X : Taxa) (C : List Net) (N : Net) : Prop :=
  ∀ Y t, lock X C Y t → restriction N Y t

def taxesBelow (t : Net) (v : ℕ) : Taxa := by
  classical
  exact (t.labels.filter (fun e => reach t v e.2)).image Prod.fst

def sameGroup (t : Net) (a b : ℕ) : Prop :=
  a ∈ taxa t ∧ b ∈ taxa t ∧ ((∃ F, cycle t F ∧ t.root ∈ ends F) ∨
    ∃ c ∈ children t t.root, a ∈ taxesBelow t c ∧ b ∈ taxesBelow t c)

def link (X : Taxa) (C : List Net) (D : Taxa) (a b : ℕ) : Prop :=
  ∃ Y t z, lock X C Y t ∧ 2≤(Y∩D).card ∧ restriction t (Y∩D) z ∧ sameGroup z a b

def parts (D : Taxa) (r : ℕ → ℕ → Prop) : Finset Taxa := by
  classical
  exact D.image (fun a => D.filter (fun b => Relation.ReflTransGen r a b))

def branchParts (N : Net) := (children N N.root).image (taxesBelow N)
def joinShape (N : Net) (P : Finset Taxa) : Prop :=
  branchParts N=P ∧ ¬∃ F, cycle N F ∧ N.root ∈ ends F

def cellsForDistance (D : Taxa) := if D.card<3 then {D} else triples D

def disagreement (D : Taxa) (A B : Net) : ℕ := by
  classical
  exact ((cellsForDistance D).filter (fun Y => ¬∃ t, restriction A Y t ∧ restriction B Y t)).card

def score (D : Taxa) (C : List Net) (N : Net) := (C.map (disagreement D N)).sum

def medoid (D : Taxa) (C : List Net) (T : Net) : Prop :=
  ∃ A ∈ C, restriction A D T ∧ ∀ B ∈ C, score D C A ≤ score D C B

-- The graph predicates use all tied choices at an indecomposable block.
inductive builds (X : Taxa) (C : List Net) : Taxa → Net → Prop
  | common {D N} (hs : D.Nonempty) (h : shared C D N) : builds X C D N
  | connected {D N} (hs : D.Nonempty) (hn : ¬∃ T, shared C D T)
      (hc : (parts D (link X C D)).card=1) (hm : medoid D C N) : builds X C D N
  | joined {D N} (hn : ¬∃ T, shared C D T) (hv : valid D N)
      (hc : 2≤(parts D (link X C D)).card) (hj : joinShape N (parts D (link X C D)))
      (subtree : Taxa → Net)
      (restricts : ∀ B ∈ parts D (link X C D), restriction N B (subtree B))
      (hchild : ∀ B ∈ parts D (link X C D), builds X C B (subtree B)) :
      builds X C D N

def commonResolved (C : List Net) (a b c : ℕ) : Prop :=
  a≠b ∧ b≠c ∧ a≠c ∧ ∀ N ∈ C, ∃ t, restriction N {a,b,c} t ∧ rank t=0 ∧
    ∃ v ∈ children t t.root, taxesBelow t v={a,b}

inductive aho (C : List Net) : Taxa → Net → Prop
  | leaf {D N} (hd : D.card=1) (h : valid D N) : aho C D N
  | joined {D N} (h : valid D N) (P : Finset Taxa)
      (hp : P=parts D (fun a b => ∃ c ∈ D, commonResolved C a b c))
      (hc : 2≤P.card) (hj : joinShape N P)
      (subtree : Taxa → Net) (restricts : ∀ B ∈ P, restriction N B (subtree B))
      (hchild : ∀ B ∈ P, aho C B (subtree B)) : aho C D N

def strictExtras (X : Taxa) (C : List Net) (N : Net) : ℕ := by
  classical
  exact ((triples X).filter (fun Y => (∃ t, restriction N Y t ∧ ¬star t) ∧
    ¬∃ t, lock X C Y t)).card

def free (X : Taxa) (C : List Net) (fixStars : Bool) : Finset Taxa := by
  classical
  exact (triples X).filter (fun Y => ¬∃ t, shared C Y t ∧ (fixStars=true ∨ ¬star t))

def admissible (X : Taxa) (C : List Net) (fixStars : Bool) (N : Net) : Prop :=
  valid X N ∧ containsLocks X C N ∧ (∀ A ∈ C, rank N ≤ rank A) ∧
    (fixStars=true → ∀ Y ∈ triples X, ∀ t, shared C Y t → restriction N Y t)

def optimal (X : Taxa) (C : List Net) (fixStars : Bool) (N : Net) : Prop :=
  admissible X C fixStars N ∧ ∀ A, admissible X C fixStars A → strictExtras X C N ≤ strictExtras X C A

def localTree (X : Taxa) (C : List Net) (N : Net) : Prop :=
  valid X N ∧ rank N=0 ∧ ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
    commonResolved C a b c → commonResolved [N] a b c

def resolvedCount (X : Taxa) (N : Net) : ℕ := by
  classical
  exact ((triples X).filter fun Y => ∃ t, restriction N Y t ∧ ¬star t).card

def lockedCount (X : Taxa) (C : List Net) : ℕ := by
  classical
  exact ((triples X).filter (fun Y => ∃ t, lock X C Y t)).card

def minILC (X : Taxa) (C : List Net) (N : Net) : Prop :=
  localTree X C N ∧ ∀ A, localTree X C A → resolvedCount X N ≤ resolvedCount X A

end TrinetLocal
