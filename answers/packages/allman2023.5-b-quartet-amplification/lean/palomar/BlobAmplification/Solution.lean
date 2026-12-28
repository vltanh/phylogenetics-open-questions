import BlobAmplification.Main

namespace BlobAmplificationChallenge

open BlobAmplification

variable {α : Type*} [DecidableEq α]

theorem closure_card_bound (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hs : seeds ⊆ quartets U) :
    (closure U T seeds).card ≤ (seeds.card + 3).choose 4 := by
  exact BlobAmplification.closure_card_bound U T seeds hs

theorem complete_collapse_requires_seeds (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hn : 4 ≤ U.card)
    (hs : seeds ⊆ quartets U) (hfull : closure U T seeds = quartets U) :
    U.card - 3 ≤ seeds.card := by
  exact BlobAmplification.complete_collapse_requires_seeds U T seeds hn hs hfull

theorem caterpillar_minimum (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {s : ℕ | ∃ seeds : Finset (Finset ℕ),
      seeds ⊆ quartets (Finset.range n) ∧ seeds.card = s ∧
      closure (Finset.range n) orderedCherries seeds = quartets (Finset.range n)}
      (n - 3) := by
  exact BlobAmplification.caterpillar_minimum n hn

theorem output_bound_attained (s : ℕ) (hs : 0 < s) :
    ∃ U : Finset ℕ, ∃ seeds : Finset (Finset ℕ),
      U.card = s + 3 ∧ seeds ⊆ quartets U ∧ seeds.card = s ∧
      (closure U orderedCherries seeds).card = (s + 3).choose 4 := by
  exact BlobAmplification.output_bound_attained s hs

theorem support_locality (U : Finset α) (T : Table α)
    (seeds : Finset (Finset α)) (hs : seeds ⊆ quartets U) :
    closure U T seeds ⊆ quartets (activeTaxa seeds) := by
  exact BlobAmplification.support_locality U T seeds hs

theorem activeTaxa_card_bound (seeds : Finset (Finset α))
    (hs : ∀ q ∈ seeds, q.card = 4) : (activeTaxa seeds).card ≤ 4 * seeds.card := by
  exact BlobAmplification.activeTaxa_card_bound seeds hs

theorem sparse_scan_bound (U : Finset α) (T : Table α)
    (seeds processed : Finset (Finset α))
    (hs : seeds ⊆ quartets U) (hp : processed ⊆ closure U T seeds) :
    scanBound seeds processed ≤ 16 * seeds.card * (seeds.card + 3).choose 4 := by
  exact BlobAmplification.sparse_scan_bound U T seeds processed hs hp

theorem one_false_seed_collapse {L R : Finset α} (T : Table α)
    (hd : Disjoint L R) {a b d e : α}
    (ha : a ∈ L) (hb : b ∈ L) (hdR : d ∈ R) (heR : e ∈ R)
    (hab : a ≠ b) (hde : d ≠ e) :
    ({a, b, d, e} : Finset α) ∉ polytomySeeds L R ∧
    closure (L ∪ R) T (insert {a, b, d, e} (polytomySeeds L R)) =
      quartets (L ∪ R) := by
  exact BlobAmplification.one_false_seed_collapse T hd ha hb hdR heR hab hde

end BlobAmplificationChallenge
