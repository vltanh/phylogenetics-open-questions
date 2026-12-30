module

public import QuotaConsensus.Veto

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


variable [DecidableEq ι] {R : Rule α ι}

omit [Fintype ι] in
theorem pool_ballots (P : Profile α ι) (hp : Ballots P) (i j : ι) :
    Ballots (pool P i j) := by
  intro k
  unfold pool
  split
  · exact (hp i).inter (hp j)
  · exact hp k

omit [Fintype ι] [Fintype α] in
theorem pool_subset (P : Profile α ι) (i j k : ι) :
    pool P i j k ⊆ P k := by
  unfold pool
  split
  · rename_i h
    rcases h with rfl | rfl
    · exact inter_subset_left
    · exact inter_subset_right
  · exact Subset.refl _

omit [Fintype ι] [Fintype α] in
theorem pool_all (P : Profile α ι) (i j : ι) (a : SP α) :
    (∀ k, a ∈ pool P i j k) ↔ ∀ k, a ∈ P k := by
  refine ⟨fun h k => pool_subset P i j k (h k), ?_⟩
  intro h k
  unfold pool
  split
  · exact mem_inter.mpr ⟨h i, h j⟩
  · exact h k

omit [Fintype α] in
theorem pool_drops (P : Profile α ι) (i j : ι) (hn : ¬P i ⊆ P j) :
    ∑ k, (pool P i j k).card < ∑ k, (P k).card := by
  apply sum_lt_sum (fun k _ => card_le_card (pool_subset P i j k))
  refine ⟨i, mem_univ _, card_lt_card ⟨pool_subset P i j i, ?_⟩⟩
  intro h
  exact hn (h.trans (by simp [pool]))

theorem pooling_strict [Nonempty ι] (h : Pooling R) (hf : Faithful R) : Strict R := by
  intro P hp a
  let U : Finset (Profile α ι) := univ.filter fun Q => Ballots Q ∧ R Q = R P ∧
    ∀ b, (∀ i, b ∈ Q i) ↔ ∀ i, b ∈ P i
  have ex : U.Nonempty := ⟨P, mem_filter.mpr ⟨mem_univ _, hp, rfl, fun _ => Iff.rfl⟩⟩
  obtain ⟨Q, hq, minimal⟩ := exists_min_image U (fun Q => ∑ k, (Q k).card) ex
  obtain ⟨_, hQ, hr, same⟩ := mem_filter.mp hq
  have all : ∀ i j, Q i ⊆ Q j := by
    intro i j
    by_contra hn
    have mem : pool Q i j ∈ U := mem_filter.mpr ⟨mem_univ _, pool_ballots _ hQ i j,
      (h _ hQ i j).trans hr, fun b => (pool_all Q i j b).trans (same b)⟩
    exact (pool_drops Q i j hn).not_ge (minimal _ mem)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hc : Q = (fun _ => Q i) := funext fun j => Subset.antisymm (all j i) (all i j)
  have out : R Q = Q i := (congrArg R hc).trans (hf _ (hQ i))
  rw [← hr, out, ← same a]
  exact ⟨fun ha j => all i j ha, fun h => h i⟩

theorem pooling_characterization [Nonempty ι] (R : Rule α ι) :
    Faithful R ∧ Pooling R ↔ Strict R := by
  refine ⟨fun h => pooling_strict h.2 h.1, ?_⟩
  intro h
  constructor
  · intro F hf
    ext a
    rw [h (fun _ => F) (fun _ => hf)]
    exact forall_const _
  · intro P hp i j
    ext a
    rw [h _ (pool_ballots P hp i j), h _ hp]
    exact pool_all P i j a

end QuotaConsensus
