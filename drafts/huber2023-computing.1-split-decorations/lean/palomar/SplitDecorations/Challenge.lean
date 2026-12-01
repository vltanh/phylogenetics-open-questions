module
public import Mathlib
public noncomputable section

namespace SplitDecorations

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

def skeleton (n : ℕ) (S : System) : Prop :=
  2≤n ∧ (Finset.range n).erase 0 ∈ S ∧ (∀ i ∈ Finset.Ico 1 n, {i} ∈ S) ∧
  (∀ A ∈ S, A.Nonempty ∧ A ⊆ (Finset.range n).erase 0) ∧
  ∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def subblocks (S : System) (A : Taxa) : System := by
  classical
  exact S.filter (fun B => B ⊂ A ∧ ¬∃ C ∈ S, B ⊂ C ∧ C ⊂ A)

def up (S : System) (A : Taxa) : Taxa := by
  classical
  exact if h : ∃ C ∈ S, A ∈ subblocks S C then Classical.choose h else ∅

def ports (n : ℕ) (S : System) (A : Taxa) := insert (Finset.range n \ A) (subblocks S A)

inductive Decoration
  | point
  | circle (word : List Taxa)
  | theta (words : List (List Taxa))
deriving DecidableEq

def validLocal (P : System) : Decoration → Prop
  | .point => P.card=3
  | .circle w => 3 ≤ w.length ∧ w.Nodup ∧ w.toFinset=P
  | .theta ws => ws.length=3 ∧ (ws.filter List.isEmpty).length≤1 ∧ ws.flatten.Nodup ∧ ws.flatten.toFinset=P

def rotate {α : Type} (i : ℕ) (w : List α) := w.drop i ++ w.take i
def sameLocal : Decoration → Decoration → Prop
  | .point,.point => True
  | .circle w,.circle v => ∃ i≤w.length, v=rotate i w ∨ v=rotate i w.reverse
  | .theta w,.theta v => v.Perm w ∨ v.Perm (w.map List.reverse)
  | _,_ => False

structure Code where
  splits : System
  diamonds : Taxa → ℕ
  shape : Taxa → Decoration

def good (n : ℕ) (C : Code) : Prop := skeleton n C.splits ∧
  ∀ A ∈ C.splits, 2≤A.card → validLocal (ports n C.splits A) (C.shape A)

def same (C D : Code) : Prop := C.splits=D.splits ∧ ∀ A ∈ C.splits,
  C.diamonds A=D.diamonds A ∧ (2≤A.card → sameLocal (C.shape A) (D.shape A))

def setId (A : Taxa) := ∑ a ∈ A, 2^a
def name (kind i j : ℕ) := Nat.pair kind (Nat.pair i j)
def tip (i : ℕ) := name 0 i 0
def point (A : Taxa) := name 1 (setId A) 0
def socket (A P : Taxa) := name 2 (setId A) (setId P)
def hub (A : Taxa) (j : ℕ) := name 3 (setId A) j
def diamondV (A : Taxa) (j pos : ℕ) := name 4 (setId A) (Nat.pair j pos)

def endpoint (C : Code) (A P : Taxa) : ℕ :=
  if A.card=1 then tip (A.toList.headD 0) else match C.shape A with
    | .point => point A
    | _ => socket A P

def segment (w : List ℕ) := (w.zip w.tail).toFinset
def localEdges (C : Code) (A : Taxa) : Finset (ℕ × ℕ) :=
  if A.card≤1 then ∅ else match C.shape A with
    | .point => ∅
    | .circle w => segment ((w++w.take 1).map (socket A))
    | .theta ws => ws.toFinset.biUnion (fun w => segment ([hub A 0]++w.map (socket A)++[hub A 1]))

def chain (A : Taxa) (b : ℕ) (x y : ℕ) : Finset (ℕ × ℕ) :=
  let d := diamondV A
  let gadget := (Finset.range b).biUnion (fun j =>
    {(d j 0,d j 1),(d j 0,d j 2),(d j 0,d j 3),(d j 1,d j 2),(d j 1,d j 3)})
  let links := (Finset.range b).image (fun j => (if j=0 then x else d (j-1) 3, d j 2))
  insert (if b=0 then x else d (b-1) 3,y) (gadget ∪ links)

def decode (n : ℕ) (C : Code) : Graph n :=
  let X := Finset.range n
  let E := C.splits.biUnion (fun A =>
    let P := up C.splits A
    let x := if P=∅ then tip 0 else endpoint C P A
    localEdges C A ∪ chain A (C.diamonds A) x (endpoint C A (X \ A)))
  ⟨incident E,E,fun j => tip j.val⟩

def thetaNumber (d : ℕ) :=
  (d.factorial*((d-1).choose 2 + 3*(d-1))/6 + if d=3 then 1 else 0)/2

def factor (d i : ℕ) : ℕ :=
  if i=0 then (if d=3 then 1 else 0)
  else if i=1 then (d-1).factorial/2 else if i=2 then thetaNumber d else 0

def vertexProduct : List ℕ → ℕ → ℕ
  | [],r => if r=0 then 1 else 0
  | d::ds,r => ∑ i ∈ Finset.range (min r 2+1), factor d i * vertexProduct ds (r-i)

def coefficient (n : ℕ) (S : System) (r : ℕ) : ℕ :=
  let ds := ((S.filter (fun A => 2≤A.card)).toList).map (fun A => (ports n S A).card)
  ∑ j ∈ Finset.range (r/2+1), (S.card+j-1).choose j * vertexProduct ds (r-2*j)

def rank {n} (G : Graph n) := G.edges.card+1-G.verts.card
def fibre (n : ℕ) (S : System) (r : ℕ) (G : Graph n) : Prop :=
  binary G ∧ bounded G 2 ∧ rank G=r ∧ ∃ C : Code, good n C ∧ C.splits=S ∧ isomorphic G (decode n C)

structure Digraph (n : ℕ) where
  verts : Finset ℕ
  arcs : Finset (ℕ × ℕ)
  root : ℕ
  lab : Fin n → ℕ

def dchildren {n} (D : Digraph n) (v : ℕ) := (D.arcs.filter (fun e => e.1=v)).image Prod.snd
def dparents {n} (D : Digraph n) (v : ℕ) := (D.arcs.filter (fun e => e.2=v)).image Prod.fst

def treeChild {n} (D : Digraph n) : Prop := 0<n ∧ D.root ∈ D.verts ∧
  incident D.arcs ⊆ D.verts ∧ Function.Injective D.lab ∧
  Finset.univ.image D.lab=D.verts.filter (fun v => dchildren D v=∅) ∧
  (∃ h : ℕ → ℕ, ∀ e ∈ D.arcs, h e.1<h e.2) ∧ dparents D D.root=∅ ∧
  (∀ v ∈ D.verts, Relation.ReflTransGen (fun a b => (a,b) ∈ D.arcs) D.root v) ∧
  ∀ v ∈ D.verts, (dchildren D v).Nonempty → ∃ w ∈ dchildren D v, (dparents D w).card=1

def reduced {n} (D : Digraph n) : Prop := ∀ e ∈ D.arcs,
  (dchildren D e.1).card≠1 ∨ (dparents D e.2).card≠1

def paths {n} (D : Digraph n) (leaf : ℕ) : ℕ → ℕ → ℕ
  | 0,v => if v=leaf then 1 else 0
  | h+1,v => if v=leaf then 1 else ∑ w ∈ dchildren D v, paths D leaf h w

def mu {n} (D : Digraph n) : Multiset (Fin n → ℕ) :=
  D.verts.val.map (fun v i => paths D (D.lab i) D.verts.card v)

def diIso {n} (D F : Digraph n) : Prop :=
  ∃ f g : ℕ → ℕ, f D.root=F.root ∧ D.verts.image f=F.verts ∧
    (∀ v ∈ D.verts, g (f v)=v) ∧ (∀ x, f (D.lab x)=F.lab x) ∧
    D.arcs.image (fun e => (f e.1,f e.2))=F.arcs

def rooted {n} (D : Digraph n) : Prop :=
  D.root ∈ D.verts ∧ incident D.arcs ⊆ D.verts ∧
  (∃ h : ℕ → ℕ, ∀ e ∈ D.arcs, h e.1<h e.2) ∧
  (∀ v ∈ D.verts, Relation.ReflTransGen (fun a b => (a,b) ∈ D.arcs) D.root v) ∧
  Finset.univ.image D.lab=D.verts.filter (fun v => dchildren D v=∅)

def cutReach {n} (D : Digraph n) (e : ℕ × ℕ) (a b : ℕ) : Prop :=
  Relation.ReflTransGen (fun u v =>
    ((u,v) ∈ D.arcs ∨ (v,u) ∈ D.arcs) ∧ (u,v) ≠ e ∧ (v,u) ≠ e) a b

end SplitDecorations

namespace SplitDecorationsChallenge
open SplitDecorations Filter

theorem mu_support {n : ℕ} (M : Multiset (Fin n → ℕ)) :
    (∃ D : Digraph n, treeChild D ∧ mu D=M) ↔
    ∃ D : Digraph n, treeChild D ∧ reduced D ∧ (mu D).toFinset=M.toFinset := by
  sorry

theorem mu_unique {n : ℕ} {D F : Digraph n} (hd : treeChild D) (hf : treeChild F)
    (hm : mu D=mu F) : diIso D F := by
  sorry

theorem decode_in_class {n : ℕ} {C : Code} (hc : good n C) :
    binary (decode n C) ∧ bounded (decode n C) 2 := by
  sorry

theorem encode_complete {n : ℕ} {G : Graph n} (hg : binary G) (hk : bounded G 2) :
    ∃ C : Code, good n C ∧ isomorphic G (decode n C) := by
  sorry

theorem encoding_exact {n : ℕ} {C D : Code} (hc : good n C) (hd : good n D) :
    isomorphic (decode n C) (decode n D) ↔ same C D := by
  sorry

theorem fibre_size {n : ℕ} {S : System} (r : ℕ) (hs : skeleton n S) :
    ∃ f : Fin (coefficient n S r) → Graph n,
      (∀ i, fibre n S r (f i)) ∧
      (∀ i j, isomorphic (f i) (f j) → i=j) ∧
      ∀ G, fibre n S r G → ∃ i, isomorphic G (f i) := by
  sorry

theorem generator_bounds {degrees : List ℕ} {e r : ℕ} (hd : ∀ d ∈ degrees, 3≤d)
    (hs : degrees.sum=2*e) (hr : r+degrees.length=e+1) :
    degrees.length+2≤2*r ∧ e+3≤3*r := by
  sorry

theorem directed_bridge {n : ℕ} {D : Digraph n} {e : ℕ × ℕ} (hd : rooted D)
    (he : e ∈ D.arcs) (hb : ¬cutReach D e e.1 e.2) :
    cutReach D e D.root e.1 ∧ ∃ i, cutReach D e e.2 (D.lab i) := by
  sorry

end SplitDecorationsChallenge
