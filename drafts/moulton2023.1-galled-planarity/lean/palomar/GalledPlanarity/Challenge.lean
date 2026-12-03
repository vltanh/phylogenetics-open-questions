module
public import Mathlib
public noncomputable section

namespace GalledPlanarity

structure Graph where
  verts : Finset ℕ
  arcs : Finset (ℕ × ℕ)

def ins (H : Graph) (v : ℕ) := (H.arcs.filter (fun e => e.2=v)).image Prod.fst
def outs (H : Graph) (v : ℕ) := (H.arcs.filter (fun e => e.1=v)).image Prod.snd
def adj (H : Graph) (a b : ℕ) := (a,b) ∈ H.arcs ∨ (b,a) ∈ H.arcs
def reach (S : Finset (ℕ × ℕ)) := Relation.ReflTransGen (fun a b => (a,b) ∈ S)
def valid (H : Graph) : Prop := ∀ e ∈ H.arcs, e.1 ∈ H.verts ∧ e.2 ∈ H.verts ∧ e.1≠e.2
def undirected (H : Graph) : Prop := valid H ∧ ∀ e ∈ H.arcs, e.1<e.2
def pairId (e : ℕ × ℕ) := Nat.pair e.1 e.2
def idOf (k v : ℕ) := Nat.pair k v
def fresh (H : Graph) := H.verts.sup id+1
def cone (H : Graph) : Graph :=
  ⟨insert (fresh H) H.verts,H.arcs ∪ H.verts.image (fun v => (fresh H,v))⟩

abbrev Rot := ℕ → List ℕ
def darts (H : Graph) := H.arcs ∪ H.arcs.image (fun e => (e.2,e.1))
def next (R : Rot) (e : ℕ × ℕ) : ℕ × ℕ :=
  let w := R e.2
  (e.2,w[(w.idxOf e.1+1)%w.length]?.getD e.1)
def faces (H : Graph) (R : Rot) : ℕ := by
  classical
  exact if H.arcs=∅ then 1 else ((darts H).filter (fun a => ∀ b ∈ darts H,
    Relation.ReflTransGen (fun i j => next R i=j) a b → pairId a≤pairId b)).card
def connectedPlanar (H : Graph) : Prop := ∃ R : Rot,
  (∀ v ∈ H.verts, (R v).Nodup ∧ (R v).toFinset=ins H v ∪ outs H v) ∧
  H.verts.card+faces H R=H.arcs.card+2
def outer (H : Graph) := connectedPlanar (cone H)

def incident (S : Finset (ℕ × ℕ)) := S.image Prod.fst ∪ S.image Prod.snd
def cycleIn (H : Graph) (C : Finset (ℕ × ℕ)) : Prop :=
  C.Nonempty ∧ C ⊆ H.arcs ∧
  (∀ v ∈ incident C, (C.filter (fun e => e.1=v ∨ e.2=v)).card=2) ∧
  ∀ a ∈ incident C, ∀ b ∈ incident C, Relation.ReflTransGen (fun u v => (u,v) ∈ C ∨ (v,u) ∈ C) a b

def cactus (H : Graph) : Prop := ∀ C D, cycleIn H C → cycleIn H D → C≠D → Disjoint C D
def linearForest (H : Graph) : Prop := (∀ C, ¬cycleIn H C) ∧ ∀ v ∈ H.verts, (ins H v ∪ outs H v).card≤2

structure Network where
  graph : Graph
  root : ℕ
  leaves : Finset ℕ

def acyclic (H : Graph) : Prop := ∃ t : ℕ → ℕ, ∀ e ∈ H.arcs, t e.1<t e.2
def rooted (N : Network) : Prop := valid N.graph ∧ acyclic N.graph ∧
  N.graph.verts.filter (fun v => ins N.graph v=∅)={N.root} ∧
  N.graph.verts.filter (fun v => outs N.graph v=∅)=N.leaves
def binary (N : Network) : Prop := rooted N ∧ ∀ v ∈ N.graph.verts,
  let d := ((ins N.graph v).card,(outs N.graph v).card)
  if v=N.root then d=(0,2) else if v ∈ N.leaves then d=(1,0) else d=(1,2) ∨ d=(2,1)

def normal (N : Network) : Prop :=
  (∀ v ∈ N.graph.verts, (outs N.graph v).Nonempty → ∃ w ∈ outs N.graph v, (ins N.graph w).card=1) ∧
  ∀ e ∈ N.graph.arcs, ¬reach (N.graph.arcs.erase e) e.1 e.2

def temporal (N : Network) : Prop := ∃ t : ℕ → ℕ, ∀ e ∈ N.graph.arcs,
  if 1<(ins N.graph e.2).card then t e.1=t e.2 else t e.1<t e.2

def treeBased (N : Network) : Prop := ∃ S : Finset (ℕ × ℕ), S ⊆ N.graph.arcs ∧
  let T : Network := ⟨⟨N.graph.verts,S⟩,N.root,N.leaves⟩
  rooted T ∧ ∀ v ∈ N.graph.verts, v≠N.root → (ins T.graph v).card=1

def treePath (D : Graph) (u v : ℕ) (w : List ℕ) : Prop :=
  w.head?=some u ∧ w.getLast?=some v ∧ w.Nodup ∧
  (∀ e ∈ w.zip w.tail, e ∈ D.arcs) ∧ ∀ x ∈ w.dropLast, (ins D x).card≤1

def galled (N : Network) : Prop := ∀ v ∈ N.graph.verts, 1<(ins N.graph v).card →
  ∃ a p q, a≠v ∧ p≠q ∧ treePath N.graph a v p ∧ treePath N.graph a v q ∧
    Disjoint p.tail.dropLast.toFinset q.tail.dropLast.toFinset

def terminal (N : Network) : Prop := let D := N.graph
  connectedPlanar ⟨insert (fresh D) D.verts, D.arcs ∪ (insert N.root N.leaves).image (fun x => (x,fresh D))⟩

def upward (N : Network) : Prop := ∃ A : Finset (ℕ × ℕ), N.graph.arcs ⊆ A ∧
  let H : Graph := ⟨N.graph.verts,A⟩
  valid H ∧ acyclic H ∧ connectedPlanar H ∧ ∃ s t, (s,t) ∈ A ∧
    H.verts.filter (fun v => ins H v=∅)={s} ∧ H.verts.filter (fun v => outs H v=∅)={t}

def returnGraph (N : Network) : Graph := ⟨N.graph.verts,
  N.graph.arcs ∪ (N.leaves.filter (fun x => (N.root,x) ∉ N.graph.arcs)).image (fun x => (x,N.root))⟩

def subdivision (G : Graph) : Graph :=
  let P := idOf 0
  let R := fun e => idOf 1 (pairId e)
  let A := G.arcs.biUnion (fun e => {(P e.1,R e),(R e,P e.2)})
  ⟨G.verts.image P ∪ G.arcs.image R,A⟩

def networkFrom (G : Graph) : Network :=
  let s := idOf 0 0
  let u := idOf 1
  let y := idOf 2
  let extra := idOf 3
  let h := fun e => idOf 4 (pairId e)
  let x := fun e => idOf 5 (pairId e)
  let isolate := G.verts.filter (fun i => ins G i ∪ outs G i=∅)
  let L := G.verts.image y ∪ isolate.image extra ∪ G.arcs.image x
  let A := G.verts.biUnion (fun i => {(s,u i),(u i,y i)}) ∪ isolate.image (fun i => (u i,extra i)) ∪
    G.arcs.biUnion (fun e => {(u e.1,h e),(u e.2,h e),(h e,x e)})
  ⟨⟨incident A,A⟩,s,L⟩

def padded (N : Network) : Network :=
  let o := idOf 0
  let b := fun e => idOf 1 (pairId e)
  let x := fun e => idOf 2 (pairId e)
  let A := N.graph.arcs.biUnion (fun e => {(o e.1,b e),(b e,o e.2),(b e,x e)})
  ⟨⟨N.graph.verts.image o ∪ incident A,A⟩,o N.root,N.leaves.image o ∪ N.graph.arcs.image x⟩

def minor (H G : Graph) : Prop := ∃ B : ℕ → Finset ℕ,
  (∀ u ∈ H.verts, (B u).Nonempty ∧ B u ⊆ G.verts ∧ ∀ a ∈ B u, ∀ b ∈ B u,
    Relation.ReflTransGen (fun x y => x ∈ B u ∧ y ∈ B u ∧ adj G x y) a b) ∧
  (∀ u ∈ H.verts, ∀ v ∈ H.verts, u≠v → Disjoint (B u) (B v)) ∧
  ∀ e ∈ H.arcs, ∃ a ∈ B e.1, ∃ b ∈ B e.2, adj G a b

end GalledPlanarity

namespace GalledPlanarityChallenge
open GalledPlanarity Filter

theorem family_classes {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    let N := networkFrom G
    rooted N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N := by
  sorry

theorem full_subdivision {G : Graph} (hg : undirected G) : outer (subdivision G) ↔ cactus G := by
  sorry

theorem planar_upward {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    (connectedPlanar (networkFrom G).graph ↔ outer G) ∧ (upward (networkFrom G) ↔ outer G) := by
  sorry

theorem return_cactus {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    connectedPlanar (returnGraph (networkFrom G)) ↔ cactus G := by
  sorry

theorem terminal_outer {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    (terminal (networkFrom G) ↔ linearForest G) ∧ (outer (networkFrom G).graph ↔ linearForest G) := by
  sorry

theorem binary_minor {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    ∃ N : Network, binary N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N ∧
      (∀ r ∈ N.graph.verts, 1<(ins N.graph r).card → outs N.graph r ⊆ N.leaves) ∧ minor (cone G) N.graph := by
  sorry

theorem padded_classes {D : Network} (hd : rooted D) : rooted (padded D) ∧ normal (padded D) ∧
    temporal (padded D) ∧ treeBased (padded D) ∧ (binary D → binary (padded D)) := by
  sorry

theorem padded_planarity {D : Network} (hd : rooted D) (hn : 2≤D.graph.verts.card) :
    (connectedPlanar (padded D).graph ↔ connectedPlanar D.graph) ∧ (upward (padded D) ↔ upward D) ∧
    (terminal (padded D) ↔ cactus D.graph) ∧ (outer (padded D).graph ↔ cactus D.graph) := by
  sorry

end GalledPlanarityChallenge
