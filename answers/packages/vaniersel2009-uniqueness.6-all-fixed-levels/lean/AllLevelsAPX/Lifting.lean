module

public import AllLevelsAPX.Rank
public import AllLevelsAPX.TraceDefs

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {k n : ℕ} {N : Network} {B C : Finset ℕ} {f : ℕ → ℕ}

theorem generator_edges (k : ℕ) (hk : 1 ≤ k) : (generator k).arcs.length = 4*k-2 := by
  by_cases one : k = 1
  · subst k
    decide
  · have no : ¬ k ≤ 1 := by omega
    simp [generator, no, List.length_flatMap]
    omega

theorem saturated_block (valid : Valid N n k) (hb : block N.toGraph B)
    (hc : C.Nonempty) (sub : C ⊆ B)
    (E : Finset (ℕ × ℕ)) (he : E ⊆ inside N.toGraph C)
    (rank : E.card + 1 = C.card + k) :
    C = B ∧ E = inside N.toGraph B ∧ (inside N.toGraph B).card + 1 = B.card + k := by
  have upper := block_bound valid hb
  have lower := card_le_card he
  have eq : C = B := by
    by_contra ne
    have := block_strict hb hc (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
    omega
  subst C
  exact ⟨rfl, eq_of_subset_of_card_le he (by omega), by omega⟩

theorem path_count (c : Subdivision k N f) :
    (segments k c.seg).length = (generator k).arcs.length + subdivisionCount k c.seg := by
  rw [segments, List.length_flatMap]
  have aux (m : ℕ) (hm : m ≤ (generator k).arcs.length) :
      ((List.range m).map fun j => (walks (c.seg j)).length).sum =
        m + ((List.range m).map fun i => (c.seg i).length - 2).sum := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
        ih (by omega)]
      have ge := c.lengths m hm
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        walks, List.length_zip, List.length_drop]
      omega
  exact aux _ le_rfl

theorem trace_cover (hk : 1 ≤ k) (valid : Valid N n k) (c : Subdivision k N f) :
    (segments k c.seg).toFinset = inside N.toGraph c.C ∧
    (inside N.toGraph c.C).card + 1 = c.C.card + k ∧ maximalBlob N c.C := by
  have count := c.count
  have nonempty : c.C.Nonempty := card_pos.mp (by omega)
  have contained : (segments k c.seg).toFinset ⊆ inside N.toGraph c.C :=
    fun e he => inside_mem.mpr (c.edges e (List.mem_toFinset.mp he))
  have rank : (segments k c.seg).toFinset.card + 1 = c.C.card + k := by
    rw [List.toFinset_card_of_nodup c.disjoint, path_count, generator_edges k hk]
    omega
  obtain ⟨_, allArcs, bk⟩ :=
    saturated_block valid c.connected nonempty (Subset.refl _) _ contained rank
  refine ⟨allArcs, bk, c.connected, ?_⟩
  intro B hB sub
  exact (saturated_block valid hB nonempty sub _ contained rank).1.symm

theorem lift_subdivision (hk : 1 ≤ k) (valid : Valid N n k) (c : Subdivision k N f) :
    jointPlacement k N f := by
  obtain ⟨allArcs, bk, maximal⟩ := trace_cover hk valid c
  have eq : (internalEdges N c.C).toFinset = inside N.toGraph c.C := by
    simp [internalEdges, inside, List.toFinset_filter]
  have nd : (internalEdges N c.C).Nodup := valid.2.1.filter _
  have cover : (segments k c.seg).Perm (internalEdges N c.C) :=
    List.perm_of_nodup_nodup_toFinset_eq c.disjoint nd (allArcs.trans eq.symm)
  refine ⟨c.C, maximal, ?_, c.embed, c.seg, c.p, c.q, c.ix,
    c.inject, c.paths, cover, c.markers, c.attach, c.ordered⟩
  rwa [← eq, List.toFinset_card_of_nodup nd] at bk

end AllLevelsAPX
