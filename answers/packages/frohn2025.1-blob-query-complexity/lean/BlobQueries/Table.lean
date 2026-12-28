module

public import BlobQueries.TableDefs
public import BlobQueries.Inference
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable {F : H → Tree α} {Y A B i j k : Finset α} {P : Finset (Finset α)} {r x : α}

variable {a b c d : α}

theorem distance_comm (D : Finset (Finset α)) (a b : α) :
    distance D a b = distance D b a := by
  apply sum_congr rfl
  intro S _
  simp [crosses, iff_comm]

theorem cross_bound (S : Finset α)
    (h : ¬(a ∈ S ∧ c ∈ S ∧ b ∉ S ∧ d ∉ S))
    (h' : ¬(a ∉ S ∧ c ∉ S ∧ b ∈ S ∧ d ∈ S)) :
    crosses S a b + crosses S c d ≤ crosses S a c + crosses S b d := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    by_cases hd : d ∈ S <;> simp_all [crosses]

theorem pair_absent (ha : a ∈ Y) (hc : c ∈ Y) (h : ¬pairs (consensus F Y) a c b d) :
    distance (consensus F Y) a b + distance (consensus F Y) c d ≤
    distance (consensus F Y) a c + distance (consensus F Y) b d := by
  unfold distance
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun S hs => cross_bound S (fun e => h ⟨S, hs, e⟩) ?_
  rintro ⟨hn, hn', hb, hd⟩
  exact h ⟨Y \ S, mem_consensus.mpr (mem_consensus.mp hs).opposite,
    mem_sdiff.mpr ⟨ha, hn⟩, mem_sdiff.mpr ⟨hc, hn'⟩,
    fun e => (mem_sdiff.mp e).2 hb, fun e => (mem_sdiff.mp e).2 hd⟩

theorem pair_incompatible [Nonempty H] (hd : d ∈ Y) (h : pairs (consensus F Y) a b c d) :
    ¬pairs (consensus F Y) a c b d := by
  obtain ⟨S, hs, sa, sb, sc, sd⟩ := h
  rintro ⟨T, ht, ta, tc, tb, td⟩
  rcases (mem_consensus.mp hs).nested (mem_consensus.mp ht) sa ta hd sd td with sub | sub
  · exact tb (sub sb)
  · exact sc (sub tc)

theorem pair_strict [Nonempty H] (hc : c ∈ Y) (hd : d ∈ Y)
    (h : pairs (consensus F Y) a b c d) :
    distance (consensus F Y) a b + distance (consensus F Y) c d <
    distance (consensus F Y) a c + distance (consensus F Y) b d := by
  have hn := pair_incompatible hd h
  obtain ⟨S, hs, sa, sb, sc, sd⟩ := h
  unfold distance
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_lt_sum ?_ ⟨S, hs, by simp [crosses, sa, sb, sc, sd]⟩
  intro T ht
  refine cross_bound T (fun e => hn ⟨T, ht, e⟩) ?_
  rintro ⟨ta, tc, tb, td⟩
  exact hn ⟨Y \ T, mem_consensus.mpr (mem_consensus.mp ht).opposite,
    mem_sdiff.mpr ⟨(mem_consensus.mp hs).sub sa, ta⟩, mem_sdiff.mpr ⟨hc, tc⟩,
    fun e => (mem_sdiff.mp e).2 tb, fun e => (mem_sdiff.mp e).2 td⟩

/-- `lem:point` The equal four-point sums characterize unresolved global quartets. -/
theorem four_point [Nonempty H] (F : H → Tree α) (ha : a ∈ Y) (hb : b ∈ Y)
    (hc : c ∈ Y) (hd : d ∈ Y) :
    entry (distance (consensus F Y)) a b c d = true ↔ BlobQuartet (consensus F Y) a b c d := by
  rw [entry, decide_eq_true_eq]
  constructor
  · rintro ⟨he, he'⟩
    refine ⟨fun h => (pair_strict hc hd h).ne he, fun h => (pair_strict hb hd h).ne he.symm,
      fun h => ?_⟩
    have ht := pair_strict hb hc h
    rw [distance_comm _ d c] at ht
    exact ht.ne he'.symm
  · rintro ⟨hab, hac, had⟩
    refine ⟨le_antisymm (pair_absent ha hc hac) (pair_absent ha hb hab),
      le_antisymm ?_ ?_⟩
    · rw [distance_comm _ c d]
      exact pair_absent ha hd had
    · rw [distance_comm _ c d]
      exact pair_absent ha hb (by
        rintro ⟨S, hs, sa, sb, sd, sc⟩
        exact hab ⟨S, hs, sa, sb, sc, sd⟩)

/-- `cor:cf` The recovered consensus gives every entry of the global B table. -/
theorem exact_table [Policy α] [Nonempty H] {p : QuartetRequest α → ConcordanceFactors}
    (hp : Strict F p) (r s : α) (xs : List α) (hnd : (r :: s :: xs).Nodup) :
    let R := evalOracle (fun q => exactCF (p q)) (reconstruct r s xs)
    let X := (r :: s :: xs).toFinset
    R.queries.length ≤ budget (xs.length + 2) ∧
      ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
        entry (distance R.value) a b c d = true ↔ BlobQuartet (consensus F X) a b c d := by
  obtain ⟨hm, _, hq⟩ := reconstruct_spec hp.exact r s xs hnd
  refine ⟨hq, ?_⟩
  rw [hm]
  exact fun _ ha _ hb _ hc _ hd => four_point F ha hb hc hd

end BlobQueries.Consensus
