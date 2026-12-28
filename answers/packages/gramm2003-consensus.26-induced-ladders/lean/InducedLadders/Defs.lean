module

public import Mathlib

/-! Unary, ordered, induced contact embeddings for ladder patterns. -/
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace InducedLadders

abbrev Contact := ℕ × ℕ

structure ContactMap where
  size : ℕ
  edges : Finset Contact

def Valid (G : ContactMap) : Prop :=
  ∀ e ∈ G.edges, e.1 < e.2 ∧ e.2 < G.size

def Incident (i : ℕ) (e : Contact) : Prop :=
  i = e.1 ∨ i = e.2

def NoIsolates (G : ContactMap) : Prop :=
  ∀ i < G.size, ∃ e ∈ G.edges, Incident i e

def Matching (G : ContactMap) : Prop :=
  ∀ i, ∀ e ∈ G.edges, ∀ f ∈ G.edges, Incident i e → Incident i f → e = f

def Embedding (P H : ContactMap) (f : Fin P.size → Fin H.size) : Prop :=
  StrictMono f ∧
    ∀ i j : Fin P.size, i < j →
      ((i.val, j.val) ∈ P.edges ↔ ((f i).val, (f j).val) ∈ H.edges)

def EmbedsFrom (P H : ContactMap) (start : ℕ) : Prop :=
  ∃ f : Fin P.size → Fin H.size, Embedding P H f ∧ ∀ i, start ≤ (f i).val

def EmbedsBetween (P H : ContactMap) (start finish : ℕ) : Prop :=
  ∃ f : Fin P.size → Fin H.size,
    Embedding P H f ∧ ∀ i, start ≤ (f i).val ∧ (f i).val ≤ finish

/-- True means parallel, and false means antiparallel. -/
def rightPosition (parallel : Bool) (n i : ℕ) : ℕ :=
  if parallel then n + i else 2 * n - 1 - i

def ladder (parallel : Bool) (r : ℕ) : ContactMap where
  size := 2 * r
  edges := (Finset.range r).image fun i => (i, rightPosition parallel r i)

def bridgeHost (G : ContactMap) (parallel : Bool) : ContactMap where
  size := 2 * G.size
  edges := G.edges ∪ (Finset.range G.size).image (fun i => (i, rightPosition parallel G.size i))

def HasIndependentSet (G : ContactMap) (r : ℕ) : Prop :=
  ∃ W : Finset ℕ, W.card = r ∧ (∀ i ∈ W, i < G.size) ∧
    ∀ i ∈ W, ∀ j ∈ W, i < j → (i, j) ∉ G.edges

def concatenate (P Q : ContactMap) : ContactMap where
  size := P.size + Q.size
  edges := P.edges ∪ Q.edges.image (fun (i, j) => (P.size + i, P.size + j))

def ladderPattern : List (Bool × ℕ) → ContactMap
  | [] => ⟨0, ∅⟩
  | (parallel, r) :: rest => concatenate (ladder parallel r) (ladderPattern rest)

/-- The contacts realizing a block cross one cut and their right endpoints follow the orientation. -/
def LadderContacts (H : ContactMap) (parallel : Bool) (r start finish : ℕ) : Prop :=
  ∃ (cut : ℕ) (chosen : Fin r → Contact),
    (∀ i, chosen i ∈ H.edges ∧ start ≤ (chosen i).1 ∧ (chosen i).1 < cut ∧
      cut ≤ (chosen i).2 ∧ (chosen i).2 ≤ finish) ∧
    ∀ i j : Fin r, i < j →
      (chosen i).1 < (chosen j).1 ∧
        (if parallel then (chosen i).2 < (chosen j).2 else (chosen j).2 < (chosen i).2)

end InducedLadders
-- END SHARED DEFINITIONS
