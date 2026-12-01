import Mathlib

/-!
Concrete finite definitions for the B-quartet inference rule.  A table records
the two cherries of each resolved quartet.  No compatibility promise on the
table is needed.  The rule is Allman--Banos--Mitchell--Rhodes (2023), Theorem 2.

This is a source-reviewed Lean draft.  It has NOT been compiled in this run.
-/

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

abbrev Table (α : Type*) := Finset α → Finset (Finset α)

def quartets (U : Finset α) : Finset (Finset α) := U.powersetCard 4

def Closed (U : Finset α) (T : Table α) (B : Finset (Finset α)) : Prop :=
  ∀ (S : Finset α), S ⊆ U → S.card = 5 →
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      S.erase a ∈ B → S.erase b ∈ B →
      (∃ c ∈ S, c ≠ a ∧ c ≠ b ∧
        (S.erase c ∈ B ∨ ({a, b} : Finset α) ∉ T (S.erase c))) →
      ∀ q ∈ quartets S, q ∈ B

noncomputable def closure (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact (quartets U).filter (fun q =>
    ∀ B : Finset (Finset α), seeds ⊆ B → Closed U T B → q ∈ B)

abbrev Block (α : Type*) := Finset α × ℕ
abbrev Forest (α : Type*) := Finset (Block α)

def mass (F : Forest α) : ℕ := F.sum (fun b => b.2)

def Good (F : Forest α) : Prop :=
  ∀ b ∈ F, 0 < b.2 ∧ b.1.card ≤ b.2 + 3

def Stable (F : Forest α) : Prop :=
  ∀ b ∈ F, ∀ c ∈ F, b ≠ c → (b.1 ∩ c.1).card ≤ 2

def Refines (F G : Forest α) : Prop :=
  ∀ b ∈ F, ∃ c ∈ G, b.1 ⊆ c.1

def merged (b c : Block α) : Block α := (b.1 ∪ c.1, b.2 + c.2)

def mergeAt (F : Forest α) (b c : Block α) : Forest α :=
  insert (merged b c) ((F.erase b).erase c)

def initialForest (seeds : Finset (Finset α)) : Forest α :=
  seeds.image (fun q => (q, 1))

def shell (F : Forest α) : Finset (Finset α) :=
  F.biUnion (fun b => quartets b.1)

def amplification (s : ℕ) : ℕ := (s + 3).choose 4

def activeTaxa (seeds : Finset (Finset α)) : Finset α :=
  seeds.biUnion id

/-- Upper count for replacement-neighbour scans on a no-repeat worklist. -/
def scanBound (seeds processed : Finset (Finset α)) : ℕ :=
  4 * (activeTaxa seeds).card * processed.card

def fanSeeds (U A : Finset α) : Finset (Finset α) :=
  (U \ A).image (fun x => insert x A)

/-- The two cherries in the quartet table of a binary caterpillar whose leaf
order is the usual order on natural numbers.  For four distinct labels, a pair
is a cherry exactly when it consists of the two smallest or the two largest. -/
noncomputable def orderedCherries (q : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact (q.powersetCard 2).filter (fun p =>
    (∀ x ∈ p, ∀ y ∈ q \ p, x < y) ∨
    (∀ x ∈ p, ∀ y ∈ q \ p, y < x))

def endpointAnchors (n : ℕ) : Finset ℕ := {0, 1, n - 1}

/-- Exact unresolved quartets of the tree with two multifurcations joined by
an edge, whose disjoint leaf sets are L and R. -/
def polytomySeeds (L R : Finset α) : Finset (Finset α) :=
  (quartets (L ∪ R)).filter (fun q =>
    3 ≤ (q ∩ L).card ∨ 3 ≤ (q ∩ R).card)

end BlobAmplification


namespace BlobAmplificationChallenge

open BlobAmplification

variable {α : Type*} [DecidableEq α]

theorem closure_card_bound (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hs : seeds ⊆ quartets U) :
    (closure U T seeds).card ≤ (seeds.card + 3).choose 4 := by
  sorry

theorem complete_collapse_requires_seeds (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hn : 4 ≤ U.card)
    (hs : seeds ⊆ quartets U) (hfull : closure U T seeds = quartets U) :
    U.card - 3 ≤ seeds.card := by
  sorry

theorem caterpillar_minimum (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {s : ℕ | ∃ seeds : Finset (Finset ℕ),
      seeds ⊆ quartets (Finset.range n) ∧ seeds.card = s ∧
      closure (Finset.range n) orderedCherries seeds = quartets (Finset.range n)}
      (n - 3) := by
  sorry

theorem output_bound_attained (s : ℕ) (hs : 0 < s) :
    ∃ U : Finset ℕ, ∃ seeds : Finset (Finset ℕ),
      U.card = s + 3 ∧ seeds ⊆ quartets U ∧ seeds.card = s ∧
      (closure U orderedCherries seeds).card = (s + 3).choose 4 := by
  sorry

theorem support_locality (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hs : seeds ⊆ quartets U) :
    closure U T seeds ⊆ quartets (activeTaxa seeds) := by
  sorry

theorem activeTaxa_card_bound (seeds : Finset (Finset α))
    (hs : ∀ q ∈ seeds, q.card = 4) : (activeTaxa seeds).card ≤ 4 * seeds.card := by
  sorry

theorem sparse_scan_bound (U : Finset α) (T : Table α)
    (seeds processed : Finset (Finset α))
    (hs : seeds ⊆ quartets U) (hp : processed ⊆ closure U T seeds) :
    scanBound seeds processed ≤ 16 * seeds.card * (seeds.card + 3).choose 4 := by
  sorry

theorem one_false_seed_collapse {L R : Finset α} (T : Table α)
    (hd : Disjoint L R) {a b d e : α}
    (ha : a ∈ L) (hb : b ∈ L) (hdR : d ∈ R) (heR : e ∈ R)
    (hab : a ≠ b) (hde : d ≠ e) :
    ({a, b, d, e} : Finset α) ∉ polytomySeeds L R ∧
    closure (L ∪ R) T (insert {a, b, d, e} (polytomySeeds L R)) =
      quartets (L ∪ R) := by
  sorry

end BlobAmplificationChallenge
