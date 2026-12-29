module
public import QuartetBootstrap.Defs
import Mathlib.Tactic
@[expose] public noncomputable section

namespace QuartetBootstrap

/-- Count vectors in lexicographic order. -/
def rows : List Counts :=
  [![0, 0, 0, 0, 5],
   ![0, 0, 0, 1, 4],
   ![0, 0, 0, 2, 3],
   ![0, 0, 0, 3, 2],
   ![0, 0, 0, 4, 1],
   ![0, 0, 0, 5, 0],
   ![0, 0, 1, 0, 4],
   ![0, 0, 1, 1, 3],
   ![0, 0, 1, 2, 2],
   ![0, 0, 1, 3, 1],
   ![0, 0, 1, 4, 0],
   ![0, 0, 2, 0, 3],
   ![0, 0, 2, 1, 2],
   ![0, 0, 2, 2, 1],
   ![0, 0, 2, 3, 0],
   ![0, 0, 3, 0, 2],
   ![0, 0, 3, 1, 1],
   ![0, 0, 3, 2, 0],
   ![0, 0, 4, 0, 1],
   ![0, 0, 4, 1, 0],
   ![0, 0, 5, 0, 0],
   ![0, 1, 0, 0, 4],
   ![0, 1, 0, 1, 3],
   ![0, 1, 0, 2, 2],
   ![0, 1, 0, 3, 1],
   ![0, 1, 0, 4, 0],
   ![0, 1, 1, 0, 3],
   ![0, 1, 1, 1, 2],
   ![0, 1, 1, 2, 1],
   ![0, 1, 1, 3, 0],
   ![0, 1, 2, 0, 2],
   ![0, 1, 2, 1, 1],
   ![0, 1, 2, 2, 0],
   ![0, 1, 3, 0, 1],
   ![0, 1, 3, 1, 0],
   ![0, 1, 4, 0, 0],
   ![0, 2, 0, 0, 3],
   ![0, 2, 0, 1, 2],
   ![0, 2, 0, 2, 1],
   ![0, 2, 0, 3, 0],
   ![0, 2, 1, 0, 2],
   ![0, 2, 1, 1, 1],
   ![0, 2, 1, 2, 0],
   ![0, 2, 2, 0, 1],
   ![0, 2, 2, 1, 0],
   ![0, 2, 3, 0, 0],
   ![0, 3, 0, 0, 2],
   ![0, 3, 0, 1, 1],
   ![0, 3, 0, 2, 0],
   ![0, 3, 1, 0, 1],
   ![0, 3, 1, 1, 0],
   ![0, 3, 2, 0, 0],
   ![0, 4, 0, 0, 1],
   ![0, 4, 0, 1, 0],
   ![0, 4, 1, 0, 0],
   ![0, 5, 0, 0, 0],
   ![1, 0, 0, 0, 4],
   ![1, 0, 0, 1, 3],
   ![1, 0, 0, 2, 2],
   ![1, 0, 0, 3, 1],
   ![1, 0, 0, 4, 0],
   ![1, 0, 1, 0, 3],
   ![1, 0, 1, 1, 2],
   ![1, 0, 1, 2, 1],
   ![1, 0, 1, 3, 0],
   ![1, 0, 2, 0, 2],
   ![1, 0, 2, 1, 1],
   ![1, 0, 2, 2, 0],
   ![1, 0, 3, 0, 1],
   ![1, 0, 3, 1, 0],
   ![1, 0, 4, 0, 0],
   ![1, 1, 0, 0, 3],
   ![1, 1, 0, 1, 2],
   ![1, 1, 0, 2, 1],
   ![1, 1, 0, 3, 0],
   ![1, 1, 1, 0, 2],
   ![1, 1, 1, 1, 1],
   ![1, 1, 1, 2, 0],
   ![1, 1, 2, 0, 1],
   ![1, 1, 2, 1, 0],
   ![1, 1, 3, 0, 0],
   ![1, 2, 0, 0, 2],
   ![1, 2, 0, 1, 1],
   ![1, 2, 0, 2, 0],
   ![1, 2, 1, 0, 1],
   ![1, 2, 1, 1, 0],
   ![1, 2, 2, 0, 0],
   ![1, 3, 0, 0, 1],
   ![1, 3, 0, 1, 0],
   ![1, 3, 1, 0, 0],
   ![1, 4, 0, 0, 0],
   ![2, 0, 0, 0, 3],
   ![2, 0, 0, 1, 2],
   ![2, 0, 0, 2, 1],
   ![2, 0, 0, 3, 0],
   ![2, 0, 1, 0, 2],
   ![2, 0, 1, 1, 1],
   ![2, 0, 1, 2, 0],
   ![2, 0, 2, 0, 1],
   ![2, 0, 2, 1, 0],
   ![2, 0, 3, 0, 0],
   ![2, 1, 0, 0, 2],
   ![2, 1, 0, 1, 1],
   ![2, 1, 0, 2, 0],
   ![2, 1, 1, 0, 1],
   ![2, 1, 1, 1, 0],
   ![2, 1, 2, 0, 0],
   ![2, 2, 0, 0, 1],
   ![2, 2, 0, 1, 0],
   ![2, 2, 1, 0, 0],
   ![2, 3, 0, 0, 0],
   ![3, 0, 0, 0, 2],
   ![3, 0, 0, 1, 1],
   ![3, 0, 0, 2, 0],
   ![3, 0, 1, 0, 1],
   ![3, 0, 1, 1, 0],
   ![3, 0, 2, 0, 0],
   ![3, 1, 0, 0, 1],
   ![3, 1, 0, 1, 0],
   ![3, 1, 1, 0, 0],
   ![3, 2, 0, 0, 0],
   ![4, 0, 0, 0, 1],
   ![4, 0, 0, 1, 0],
   ![4, 0, 1, 0, 0],
   ![4, 1, 0, 0, 0],
   ![5, 0, 0, 0, 0]]

theorem rows_length : rows.length = 126 := by decide +kernel

private def indexCode (c : Counts) : ℕ :=
  ((((c 0).val * 6 + (c 1).val) * 6 + (c 2).val) * 6 + (c 3).val) * 6 + (c 4).val

theorem rows_nodup : rows.Nodup := by
  apply List.Nodup.of_map indexCode
  have ord : (rows.map indexCode).IsChain (· < ·) := by decide
  exact (List.isChain_iff_pairwise.mp ord).nodup

private def sizeOfRow (c : Counts) : ℕ :=
  (c 0).val + ((c 1).val + ((c 2).val + ((c 3).val + (c 4).val)))

private theorem rows_subset : rows.toFinset ⊆ countVectors := by
  have ok : rows.all (fun c => sizeOfRow c == 5) = true := by decide
  intro c hc
  have eq : sizeOfRow c = 5 := eq_of_beq (List.all_eq_true.mp ok c (List.mem_toFinset.mp hc))
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  simpa [Fin.sum_univ_succ,sizeOfRow] using eq

/-- The multiset of sampled indices recovers every entry of its count vector. -/
private theorem count_bound : countVectors.card ≤ 126 := by
  let f : ↥countVectors → Sym (Fin 5) 5 := fun c =>
    ⟨∑ i, Multiset.replicate (c.val i).val i, by
      simpa only [Multiset.card_sum, Multiset.card_replicate] using
        (Finset.mem_filter.mp c.property).2⟩
  have recover (c : ↥countVectors) (i : Fin 5) :
      Multiset.count i (f c).val = (c.val i).val := by
    change Multiset.count i (∑ j, Multiset.replicate (c.val j).val j) = _
    simp [Multiset.count_sum', Multiset.count_replicate]
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [← recover a i,h,recover b i]
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_fin] at h
  exact h.trans (by decide)

theorem rows_exact : rows.toFinset = countVectors := by
  apply Finset.eq_of_subset_of_card_le rows_subset
  rw [List.toFinset_card_of_nodup rows_nodup, rows_length]
  exact count_bound

theorem countVectors_card : countVectors.card = 126 := by
  rw [← rows_exact, List.toFinset_card_of_nodup rows_nodup, rows_length]

theorem sum_multiplicity : (∑ c ∈ countVectors, multiplicity c) = 3125 := by
  rw [← rows_exact, List.sum_toFinset multiplicity rows_nodup]
  unfold multiplicity
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  decide +kernel

end QuartetBootstrap
