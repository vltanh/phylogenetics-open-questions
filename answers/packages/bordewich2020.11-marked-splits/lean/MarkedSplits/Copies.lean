module

public import MarkedSplits.Model

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

abbrev Paint := Fin 4 → V → V

def copies (H : Coloured) (s : Paint) (v : V) : Finset V :=
  (univ.filter fun i => reaches (H.paths i) H.G.root v).image fun i => s i v

def wires (H : Coloured) (s : Paint) (i : Fin 4) : Finset Arc :=
  (H.paths i).image fun e => (s i e.1,s i e.2)

def splitGraph (H : Coloured) (s : Paint) : Coloured :=
  ⟨⟨H.G.vertices.biUnion (copies H s),univ.biUnion (wires H s),H.G.root⟩,wires H s⟩

structure Coherent (P : Profile) (H : Coloured) (s : Paint) (π : V → V) : Prop where
  base : ∀ i, s i H.G.root = H.G.root
  fixed : ∀ i, ∀ v ∈ tips P.taxa, s i v = v
  projection : ∀ i, ∀ v ∈ H.G.vertices, π (s i v) = v
  ports : ∀ i j, ∀ e ∈ H.paths i ∩ H.paths j, s i e.1 = s j e.1 ↔ s i e.2 = s j e.2

def conflicts (H : Coloured) : Finset V :=
  H.G.vertices.filter fun v => (pre H.G.arcs v).card = 2 ∧
    ∀ p ∈ pre H.G.arcs v, ∃ i j, i ≠ j ∧ (p,v) ∈ H.paths i ∩ H.paths j

def protectedArm (H : Coloured) (s : Paint) (v : V) : Prop :=
  ∃ p i j, i ≠ j ∧ (p,v) ∈ H.paths i ∩ H.paths j ∧ s i v = s j v

def covered (H : Coloured) (s : Paint) : Prop :=
  ∀ v ∈ conflicts H, ∃ p i j w, i ≠ j ∧ (p,v) ∈ H.paths i ∩ H.paths j ∧
    s i w = s j w ∧ undirected (H.paths i ∩ H.paths j) w v

def incoming (H : Coloured) (s : Paint) (π : V → V) (v : V) : Finset Arc :=
  (splitGraph H s).G.arcs.filter fun e => π e.2 = v

def shape (P : Profile) (H : Coloured) : Prop :=
  let G := H.G
  G.root ∈ G.vertices ∧ G.root ∉ tips P.taxa ∧ tips P.taxa ⊆ G.vertices ∧
  (∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
  (∃ h : V → ℕ, ∀ e ∈ G.arcs, h e.1 < h e.2) ∧
  (∀ v ∈ G.vertices,
    (if v = G.root then (pre G.arcs v).card = 0 else 1 ≤ (pre G.arcs v).card) ∧
    (post G.arcs v).card ≤ 2 ∧
    (if v = G.root then (post G.arcs v).card = 1 else
      (post G.arcs v).card = 0 ↔ v ∈ tips P.taxa)) ∧
  (∀ e ∈ G.arcs, ∃ i, e ∈ H.paths i) ∧ ∀ i,
    let A := H.paths i
    A ⊆ G.arcs ∧
    (∀ x ∈ P.taxa, reaches A G.root (.inl x)) ∧
    (∀ e ∈ A, (pre A e.2).card = 1 ∧ reaches A G.root e.1 ∧ ∃ x ∈ P.taxa, reaches A e.2 (.inl x)) ∧
    clades G A P.taxa = P.rows i

def exposed (H : Coloured) (s : Paint) : Finset V :=
  (conflicts H).filter fun v => ¬ protectedArm H s v

end MarkedSplits
