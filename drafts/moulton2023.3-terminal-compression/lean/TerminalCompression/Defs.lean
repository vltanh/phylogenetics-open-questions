module
public import Mathlib
public noncomputable section

namespace TerminalCompression

structure Net (n : ℕ) where
  verts : Finset ℕ
  arcs : Finset (ℕ × ℕ)
  root : ℕ
  leaf : Fin n → ℕ

def ins (A : Finset (ℕ × ℕ)) (v : ℕ) := (A.filter (fun e => e.2=v)).image Prod.fst
def outs (A : Finset (ℕ × ℕ)) (v : ℕ) := (A.filter (fun e => e.1=v)).image Prod.snd
def reach (A : Finset (ℕ × ℕ)) := Relation.ReflTransGen (fun u v => (u,v) ∈ A)

def rooted {n} (G : Net n) : Prop :=
  0<n ∧ G.root ∈ G.verts ∧ Function.Injective G.leaf ∧
  (∀ e ∈ G.arcs, e.1 ∈ G.verts ∧ e.2 ∈ G.verts) ∧
  (∃ h : ℕ → ℕ, ∀ e ∈ G.arcs, h e.1<h e.2) ∧
  G.verts.filter (fun v => ins G.arcs v=∅)={G.root} ∧
  Finset.univ.image G.leaf=G.verts.filter (fun v => outs G.arcs v=∅)

def normal {n} (G : Net n) : Prop := rooted G ∧
  (∀ v ∈ G.verts, (ins G.arcs v).card≠1 ∨ (outs G.arcs v).card≠1) ∧
  (∀ v ∈ G.verts, (outs G.arcs v).Nonempty → ∃ w ∈ outs G.arcs v, (ins G.arcs w).card=1) ∧
  ∀ e ∈ G.arcs, ¬reach (G.arcs.erase e) e.1 e.2

def eligible {n} (G : Net n) := G.arcs.filter (fun e => (outs G.arcs e.1).card=1 ∧ (ins G.arcs e.2).card=1)

def headOf {n} (G : Net n) (v : ℕ) : ℕ := by
  classical
  exact if h : ∃ u ∈ G.verts, ins (eligible G) u=∅ ∧ reach (eligible G) u v
    then Classical.choose h else v

def tailOf {n} (G : Net n) (v : ℕ) : ℕ := by
  classical
  exact if h : ∃ u ∈ G.verts, outs (eligible G) u=∅ ∧ reach (eligible G) v u
    then Classical.choose h else v

def comp {n} (G : Net n) : Net n :=
  let f := headOf G
  ⟨G.verts.image f, (G.arcs.image (fun e => (f e.1,f e.2))).filter (fun e => e.1≠e.2),
   f G.root,fun i => f (G.leaf i)⟩

def apex {n} (G : Net n) := G.verts.sup id+1

structure ArcGraph where
  verts : Finset ℕ
  arcs : Finset (ℕ × ℕ)

def augment {n} (G : Net n) (t : ℕ) : ArcGraph :=
  ⟨insert t G.verts, G.arcs ∪ (insert G.root (Finset.univ.image G.leaf)).image (fun v => (v,t))⟩

abbrev Rotation := ℕ → List ℕ

def darts (H : ArcGraph) := H.arcs ∪ H.arcs.image (fun e => (e.2,e.1))
def successor (w : List ℕ) (u : ℕ) : ℕ := w[(w.idxOf u+1)%w.length]?.getD u
def faceStep (R : Rotation) (d : ℕ × ℕ) := (d.2,successor (R d.2) d.1)

def faces (H : ArcGraph) (R : Rotation) : ℕ := by
  classical
  let D := darts H
  exact (D.filter (fun a => ∀ b ∈ D,
    Relation.ReflTransGen (fun i j => faceStep R i=j) a b → Nat.pair a.1 a.2≤Nat.pair b.1 b.2)).card

def sphere (H : ArcGraph) (R : Rotation) : Prop :=
  (∀ v ∈ H.verts, (R v).Nodup ∧ (R v).toFinset=ins H.arcs v ∪ outs H.arcs v) ∧
  H.verts.card+faces H R=H.arcs.card+2

def cyclicEq (a b : List ℕ) : Prop := ∃ i≤a.length, b=a.drop i++a.take i
def rotationEq (H : ArcGraph) (R S : Rotation) := ∀ v ∈ H.verts, cyclicEq (R v) (S v)

def consecutive (w : List ℕ) (P : Finset ℕ) : Prop :=
  ∃ a b : List ℕ, cyclicEq w (a++b) ∧ a.toFinset=P ∧ ∀ x ∈ b, x ∉ P

def terminalPlanar {n} (G : Net n) : Prop := ∃ R : Rotation, sphere (augment G (apex G)) R

def after (w : List ℕ) (v : ℕ) := w.drop (w.idxOf v+1) ++ w.take (w.idxOf v)

def project {n} (G : Net n) (R : Rotation) : Rotation := fun h =>
  let t := apex G
  let q := fun v => if v=t then t else headOf G v
  if h=t then (R h).map q else
    let z := tailOf G h
    if z=h then (R h).map q else
      let first := (outs (eligible G) h).toList.headD h
      let last := (ins (eligible G) z).toList.headD z
      ((after (R h) first)++(after (R z) last)).map q

def cluster {n} (G : Net n) (v : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => reach G.arcs v (G.leaf i))

def clusters {n} (G : Net n) := G.verts.image (cluster G)

def pyramid {n : ℕ} (C : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ C, ∀ B ∈ C, (A ∩ B).Nonempty → A ∩ B ∈ C) ∧
  ∃ o : Fin n ≃ Fin n, ∀ A ∈ C, ∀ i ∈ A, ∀ j ∈ A, ∀ k, o i≤o k → o k≤o j → k ∈ A

end TerminalCompression
