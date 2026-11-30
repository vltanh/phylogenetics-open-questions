import SparseSeptet.Main

set_option autoImplicit false
open SparseSeptet

namespace SparseSeptetChallenge

theorem all_sextet_supports_six :
    ∀ k ∈ allSextets, (keySupport k).card = 6 := by
  exact SparseSeptet.all_sextet_supports_six

theorem row_keys_valid :
    ∀ i : CycleIndex, ∀ k ∈ cycleKeys (rowLab i), k ∈ allSextets := by
  exact SparseSeptet.row_keys_valid

theorem star_keys_valid : ∀ i : Fin 4, starKey i ∈ allSextets := by
  exact SparseSeptet.star_keys_valid

theorem map_key_support {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (k : CoordKey) :
    keySupport (mapKey lab k) = (keySupport k).image lab := by
  exact SparseSeptet.map_key_support lab k

theorem mapped_support_six {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (hinj : Function.Injective lab)
    (k : CoordKey) (hk : k ∈ allSextets) :
    (keySupport (mapKey lab k)).card = 6 := by
  exact SparseSeptet.mapped_support_six lab hinj k hk

theorem mapped_support_subset {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (k : CoordKey) :
    keySupport (mapKey lab k) ⊆ Finset.univ.image lab := by
  exact SparseSeptet.mapped_support_subset lab k

theorem cycle_zero (w : CoordKey → ℚ) (lab : Fin 7 → Fin 7)
    (h : ∀ k ∈ cycleKeys lab, w k = 0) : cycleValue w lab = 0 := by
  exact SparseSeptet.cycle_zero w lab h

theorem zero_table (w : CoordKey → ℚ)
    (h : ∀ k ∈ allSextets, w k = 0) : septetTwice w = 0 := by
  exact SparseSeptet.zero_table w h

theorem candidate_iff {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S)
    (Q : Finset α) (hQU : Q ⊆ U) (hQ : Q.card = 7) :
    Q ∈ candidateSupports U S ↔ ∃ T ∈ S, T ⊆ Q := by
  exact SparseSeptet.candidate_iff U S hS Q hQU hQ

theorem sparse_omission_exact {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S)
    (w : Key α → ℚ) (hw : supportedBy S w)
    (lab : Fin 7 → α) (hinj : Function.Injective lab)
    (hlab : ∀ i, lab i ∈ U)
    (hmiss : Finset.univ.image lab ∉ candidateSupports U S) :
    septetTwice (fun k => w (mapKey lab k)) = 0 := by
  exact SparseSeptet.sparse_omission_exact U S hS w hw lab hinj hlab hmiss

theorem unique_owner {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (rank : Finset α → ℕ)
    (hrank : Set.InjOn rank (S : Set (Finset α))) (Q : Finset α)
    (h : ∃ T ∈ S, T ⊆ Q) : ∃! T, owns S rank T Q := by
  exact SparseSeptet.unique_owner S rank hrank Q h

theorem unique_extension {α : Type*} [DecidableEq α]
    (T Q : Finset α) (hT : T.card = 6) (hQ : Q.card = 7) (hTQ : T ⊆ Q) :
    ∃! x, x ∉ T ∧ insert x T = Q := by
  exact SparseSeptet.unique_extension T Q hT hQ hTQ

theorem candidate_visits_exact {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    candidateVisits U S = S.card * (U.card - 6) := by
  exact SparseSeptet.candidate_visits_exact U S hS

theorem candidate_count_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    (candidateSupports U S).card ≤ S.card * (U.card - 6) := by
  exact SparseSeptet.candidate_count_bound U S hS

theorem evaluation_budget {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    35280 * (candidateSupports U S).card ≤ 35280 * (S.card * (U.card - 6)) := by
  exact SparseSeptet.evaluation_budget U S hS

theorem total_probe_budget {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    7 * candidateVisits U S + 35280 * (candidateSupports U S).card ≤
      35287 * (S.card * (U.card - 6)) := by
  exact SparseSeptet.total_probe_budget U S hS

theorem constant_table (c : ℚ) (hc : 0 ≤ c) : septetTwice (fun _ => c) = c := by
  exact SparseSeptet.constant_table c hc

theorem septets_per_support {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 7) : (Q.powersetCard 3).card = 35 := by
  exact SparseSeptet.septets_per_support Q hQ

theorem owner_probes_per_support {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 7) : (Q.powersetCard 6).card = 7 := by
  exact SparseSeptet.owner_probes_per_support Q hQ

theorem dense_output_count {α : Type*} [DecidableEq α] (U : Finset α) :
    (U.powersetCard 7).card * (Nat.choose 7 3) = 35 * U.card.choose 7 := by
  exact SparseSeptet.dense_output_count U

theorem cycle_star (q : Fin 4 → ℚ) (i : CycleIndex) :
    cycleValue (starWeight q) (rowLab i) =
      q (bIndex (perm4 i.2 0)) + q (bIndex (perm4 i.2 3)) := by
  exact SparseSeptet.cycle_star q i

theorem star_formula (q : Fin 4 → ℚ) :
    septetTwice (starWeight q) = max 0 (pairMinimum q) := by
  exact SparseSeptet.star_formula q

theorem star_positive_iff (q : Fin 4 → ℚ) (hq : ∀ i, 0 ≤ q i) :
    0 < septetTwice (starWeight q) ↔
      ∀ i j : Fin 4, i ≠ j → q i ≠ 0 ∨ q j ≠ 0 := by
  exact SparseSeptet.star_positive_iff q hq

theorem dna_star_bridge : ∀ k, dnaWeight k = starWeight exampleQ k := by
  exact SparseSeptet.dna_star_bridge

theorem dna_counterexample : septetTwice dnaWeight / 6 = 1 / 6 := by
  exact SparseSeptet.dna_counterexample

theorem dna_zero_initial_sextets :
    ∀ k ∈ allSextets, (6 : Fin 7) ∉ keySupport k → dnaWeight k = 0 := by
  exact SparseSeptet.dna_zero_initial_sextets

end SparseSeptetChallenge
