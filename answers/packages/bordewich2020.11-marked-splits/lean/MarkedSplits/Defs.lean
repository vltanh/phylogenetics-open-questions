module
public import Mathlib
@[expose] public noncomputable section

namespace MarkedSplits

abbrev V := Sum ℕ ℕ
abbrev Arc := V × V
structure Graph where
  vertices : Finset V
  arcs : Finset Arc
  root : V

def pre (A : Finset Arc) (v : V) := (A.filter fun e => e.2 = v).image Prod.fst
def post (A : Finset Arc) (v : V) := (A.filter fun e => e.1 = v).image Prod.snd


def rank (G : Graph) : ℕ := (G.arcs.card+1)-G.vertices.card

def reaches (A : Finset Arc) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ A) u v


structure Coloured where
  G : Graph
  paths : Fin 4 → Finset Arc


def hidden (H : Coloured) : Finset V := by
  classical
  exact H.G.vertices.filter fun v =>
    (post H.G.arcs v).card = 2 ∧ ∀ i, (post (H.paths i) v).card < 2

def fullyVisited (H : Coloured) : Prop := ∀ v ∈ hidden H, ∀ i, (post (H.paths i) v).Nonempty

def WidthLE (H : Coloured) (w : ℕ) : Prop := ∀ i (S : Finset V), S ⊆ hidden H →
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ reaches (H.paths i) u v) → S.card ≤ w


end MarkedSplits
