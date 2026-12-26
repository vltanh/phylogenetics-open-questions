module

public import LongEdgeParsimony.Circle

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

theorem adjacent_covers {M : ℕ} (g : Genome M) (x : Extremity M) :
    ∃ f ∈ Adj g, x ∈ f := by
  have he : x.1 ∈ g.val.map Prod.fst := List.mem_toFinset.mp (by rw [unsigned_complete]; simp)
  obtain ⟨a, ha, he⟩ := List.mem_map.mp he
  obtain ⟨u, v, huv⟩ := List.mem_iff_append.mp ha
  rw [adj_circle, huv, circle_rotate, List.cons_append]
  by_cases hs : x.2 = a.2
  · have hh : x = a := Prod.ext he.symm hs
    rw [hh]
    refine ⟨Joint ((a::(v++u)).getLast (by simp)) a, ?_, ?_⟩
    · exact mem_union_right _ (by simp [link])
    · simp [Joint]
  · have hh : x = (a.1,!a.2) := Prod.ext he.symm (by cases hx : x.2 <;> cases ha : a.2 <;> simp [hx,ha] at hs ⊢)
    rw [hh]
    cases v ++ u with
    | nil =>
      refine ⟨Joint a a, ?_, by simp [Joint]⟩
      simp [circle, link]
    | cons b t =>
      refine ⟨Joint a b, ?_, by simp [Joint]⟩
      simp [circle, chain]

theorem adjacent_arity {M : ℕ} (g : Genome M) {f : Adjacency M} (hf : f ∈ Adj g) :
    f.card ≤ 2 := by
  unfold Adj at hf
  obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
  unfold Joint
  exact (card_insert_le _ _).trans (by simp)

theorem adj_card_le {M : ℕ} (g : Genome M) : (Adj g).card ≤ M := by
  unfold Adj
  apply (List.toFinset_card_le _).trans
  rw [List.length_map, List.length_zip]
  exact (min_le_left _ _).trans_eq g.property.2

theorem adjacent_matching {M : ℕ} (g : Genome M) :
    (Adj g).card = M ∧ ∀ x : Extremity M, ((Adj g).filter fun f => x ∈ f).card = 1 := by
  have hle (x : Extremity M) (_ : x ∈ univ) :
      1 ≤ ((Adj g).filter fun f => x ∈ f).card := by
    obtain ⟨f, hf, he⟩ := adjacent_covers g x
    exact card_pos.mpr ⟨f, mem_filter.mpr ⟨hf, he⟩⟩
  have hh : (∑ x : Extremity M, ((Adj g).filter fun f => x ∈ f).card) ≤
      (Adj g).card * 2 := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _f ∈ Adj g, 2 := by
        apply sum_le_sum
        intro f hf
        simpa using adjacent_arity g hf
      _ = _ := by simp
  have hsum : (∑ _x : Extremity M, (1 : ℕ)) = M * 2 := by simp [Extremity]
  have h := sum_le_sum hle
  have hb := adj_card_le g
  refine ⟨by omega, ?_⟩
  intro x
  exact ((sum_eq_sum_iff_of_le hle).mp (by omega) x (mem_univ _)).symm

theorem adjacent_unique {M : ℕ} (g : Genome M) {f h : Adjacency M} {x : Extremity M}
    (hf : f ∈ Adj g) (hh : h ∈ Adj g) (hxf : x ∈ f) (hxh : x ∈ h) : f = h := by
  obtain ⟨a, ha⟩ := card_eq_one.mp ((adjacent_matching g).2 x)
  exact (mem_singleton.mp (ha ▸ (mem_filter.mpr ⟨hf, hxf⟩ :
    f ∈ (Adj g).filter fun F => x ∈ F))).trans
    (mem_singleton.mp (ha ▸ (mem_filter.mpr ⟨hh, hxh⟩ :
      h ∈ (Adj g).filter fun F => x ∈ F))).symm

end LongEdgeParsimonyProof
