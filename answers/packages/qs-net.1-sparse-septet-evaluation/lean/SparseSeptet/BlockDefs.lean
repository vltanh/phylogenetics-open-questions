module

public import SparseSeptet.FullDefs

@[expose] public section

namespace SparseSeptet

variable {α : Type*} [DecidableEq α]

/-- Either side can carry the triple. Orient the decoded partition by r. -/
def orient (U A : Finset α) (r : α) : Finset α := if r ∈ A then A else U \ A

def seedPool (U H : Finset α) : Finset (Finset α × Finset α) :=
  (H.powersetCard 3).biUnion fun T =>
    ((U \ T).powersetCard 4).image (fun D => (T, D))

def seedOutput (f : SeptetTable α) (U H : Finset α) (r : α) : Finset (Finset α) :=
  ((seedPool U H).filter (fun z => 0 < f z.1 z.2)).image
    (fun z => orient U (decodeSide f U z.1 z.2) r)

def CoversEight (G : Finset (Finset α)) (U : Finset α) : Prop :=
  ∀ R ⊆ U, R.card ≤ 8 → ∃ V ∈ G, R ⊆ V

def usable (G : Finset (Finset α)) (A B : Finset α) : Finset (Finset α) :=
  G.filter fun V => 4 ≤ (A ∩ V).card ∧ 4 ≤ (B ∩ V).card

def combine (G : Finset (Finset α)) (A B : Finset α)
    (table : Finset α → Finset α → Finset α → ℚ) : ℚ :=
  finiteMin ((usable G A B).image (fun V => table V (A ∩ V) (B ∩ V)))

/-- At most eight occupied cells, identified by the function c. -/
def window {β : Type*} [DecidableEq β] (c : α → β)
    (U : Finset α) (J : Finset β) : Finset α :=
  U.filter fun x => c x ∈ J

/-- A proper same-level subwindow, or the union of finer blocks
meeting every current block. -/
def children {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (c : α → β) (d : α → γ) (U : Finset α) : Finset (Finset α) :=
  ((U.image c).image fun j => U.filter (fun x => c x ≠ j)) ∪
  ((((U.image d).powerset).filter fun J =>
    J.card ≤ 8 ∧ (window d U J).image c = U.image c).image (window d U))

/-- Normalized work at width 2^j for a block family on 2^h padded taxa. -/
def levelCost (h j p q : ℕ) : ℕ :=
  (2 ^ (h - j)) ^ p * (2 ^ j) ^ q

/-- The binary column indexed by C supports A against B in either orientation. -/
def binarySupport (A B C : Finset α) : Prop :=
  (A ⊆ C ∧ Disjoint B C) ∨ (B ⊆ C ∧ Disjoint A C)

instance (A B C : Finset α) : Decidable (binarySupport A B C) := by
  unfold binarySupport
  infer_instance

end SparseSeptet
