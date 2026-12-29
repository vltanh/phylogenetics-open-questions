module

public import BlobQueries.ConsensusDefs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

/-- A deterministic order of distinct branches and a representative rule.
Both functions receive only labels. -/
class Policy (α : Type) where
  order : Finset (Finset α) → List (Finset α)
  mem : ∀ {s i}, i ∈ order s ↔ i ∈ s
  nodup : ∀ s, (order s).Nodup
  choose : α → Finset α → α
  chosen : ∀ r (i : Finset α), i.Nonempty → choose r i ∈ i

/-- Lexicographic enumeration after sorting the labels in each block. -/
def lexical {α : Type} [LinearOrder α] (P : Finset (Finset α)) : List (Finset α) :=
  ((P.image fun s => s.sort (· ≤ ·)).sort (· ≤ ·)).map List.toFinset

instance sortedPolicy {α : Type} [LinearOrder α] : Policy α where
  order := lexical
  mem {s i} := by
    simp only [lexical, List.mem_map, mem_sort, mem_image]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      simpa using hj
    · exact fun h => ⟨_, ⟨i, h, rfl⟩, sort_toFinset _ _⟩
  nodup s := by
    refine List.Nodup.map_on ?_ (sort_nodup _ _)
    intro xs hx ys hy heq
    obtain ⟨i, _, rfl⟩ := mem_image.mp ((mem_sort _).mp hx)
    obtain ⟨j, _, rfl⟩ := mem_image.mp ((mem_sort _).mp hy)
    rw [sort_toFinset, sort_toFinset] at heq
    rw [heq]
  choose r i := if h : i.Nonempty then i.min' h else r
  chosen r i h := by simp [h, min'_mem]

variable {α : Type} [Policy α]

/-- One taxon per branch, chosen without looking at the oracle. -/
def rep (r : α) (i : Finset α) : α := Policy.choose r i

def askAt (x r : α) (i j k : Finset α) : QuartetRequest α :=
  ⟨x, rep r i, rep r j, rep r k⟩

end BlobQueries.Consensus
