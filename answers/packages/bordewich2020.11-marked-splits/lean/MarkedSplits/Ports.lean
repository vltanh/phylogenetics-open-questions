module

public import MarkedSplits.Copies

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

abbrev Slot := Fin 4 × V
abbrev Position := Fin 4 → V ≃ V

structure Instructions where
  edges : Fin 4 → Finset Arc
  source : Fin 4 → Arc → Fin 2
  target : Fin 4 → Arc → Fin 4
  seeds : Finset (Slot × Slot)

inductive Joined (D : Instructions) : Slot → Slot → Prop
  | refl (a) : Joined D a a
  | symm {a b} : Joined D a b → Joined D b a
  | trans {a b c} : Joined D a b → Joined D b c → Joined D a c
  | seed {a b} : (a,b) ∈ D.seeds → Joined D a b
  | up {i j a b c d} : (a,b) ∈ D.edges i → (c,d) ∈ D.edges j →
      D.target i (a,b) = D.target j (c,d) →
      Joined D (i,b) (j,d) → Joined D (i,a) (j,c)
  | down {i j a b c d} : (a,b) ∈ D.edges i → (c,d) ∈ D.edges j →
      D.source i (a,b) = D.source j (c,d) →
      Joined D (i,a) (j,c) → Joined D (i,b) (j,d)

def actual (L : Position) (a : Slot) : V := (L a.1).symm a.2

def slot (L : Position) (i : Fin 4) (v : V) : Slot := (i,L i v)

def move (L : Position) (i : Fin 4) (e : Arc) : Arc := (L i e.1,L i e.2)

structure Accurate (P : Profile) (H : Coloured) (D : Instructions) (L : Position) : Prop where
  trace : ∀ i, D.edges i = (H.paths i).image (move L i)
  inPort : ∀ i j, ∀ e ∈ H.paths i, ∀ f ∈ H.paths j,
    e.2 = f.2 → (D.target i (move L i e) = D.target j (move L j f) ↔ e.1 = f.1)
  outPort : ∀ i j, ∀ e ∈ H.paths i, ∀ f ∈ H.paths j,
    e.1 = f.1 → (D.source i (move L i e) = D.source j (move L j f) ↔ e.2 = f.2)
  honest : ∀ a b, (a,b) ∈ D.seeds → actual L a = actual L b
  labels : ∀ v ∈ insert H.G.root (tips P.taxa), ∀ i j, (slot L i v,slot L j v) ∈ D.seeds

structure Faithful (P : Profile) (H : Coloured) (D : Instructions) (L : Position) : Prop
    extends Accurate P H D L where
  hit : ∀ v ∈ conflicts H, ∃ p i j w, i ≠ j ∧ (p,v) ∈ H.paths i ∩ H.paths j ∧
    Joined D (slot L i w) (slot L j w) ∧ undirected (H.paths i ∩ H.paths j) w v

def realization (D : Instructions) (L : Position) (s : Paint) : Prop :=
  ∀ i j v w, (s i v = s j w ↔ Joined D (slot L i v) (slot L j w))

def compulsory (P : Profile) (G : Graph) (L : Position) : Finset (Slot × Slot) :=
  (insert G.root (tips P.taxa)).biUnion fun v =>
    (univ ×ˢ univ).image fun ij => (slot L ij.1 v,slot L ij.2 v)

def clues (P : Profile) (G : Graph) (D : Instructions) (L : Position) :=
  D.seeds \ compulsory P G L

def serial (H : Coloured) (i : Fin 4) : Finset V :=
  H.G.vertices.filter fun v => v ≠ H.G.root ∧ (post (H.paths i) v).card = 1

def unresolved (H : Coloured) (D : Instructions) (L : Position) : Finset V :=
  (conflicts H).filter fun v =>
    ¬ ∃ p i j, i ≠ j ∧ (p,v) ∈ H.paths i ∩ H.paths j ∧ Joined D (slot L i v) (slot L j v)

def bridged (H : Coloured) (D : Instructions) (L : Position) : Prop :=
  ∀ v ∈ hidden H, ∃ a b i j, a ≠ b ∧ (v,a) ∈ H.paths i ∧ (v,b) ∈ H.paths j ∧
    Joined D (slot L i v) (slot L j v)

def identified (H : Coloured) (D : Instructions) (L : Position) (v : V) : Prop :=
  ∀ i j, reaches (H.paths i) H.G.root v → reaches (H.paths j) H.G.root v →
    Joined D (slot L i v) (slot L j v)

end MarkedSplits
