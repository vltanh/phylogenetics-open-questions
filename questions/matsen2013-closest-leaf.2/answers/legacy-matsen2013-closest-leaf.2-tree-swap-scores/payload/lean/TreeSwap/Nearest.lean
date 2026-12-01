module

public import TreeSwap.Defs

@[expose] public section

namespace TreeSwap
open Finset

theorem nearest_eq_of_witness {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (S : Finset V) (x a : V) (ha : a ∈ S)
    (least : ∀ v ∈ S, d x a ≤ d x v) : nearest d S x = d x a := by
  classical
  have hn : (S.image (d x)).Nonempty := ⟨d x a, mem_image.mpr ⟨a, ha, rfl⟩⟩
  rw [nearest, dif_pos hn]
  apply le_antisymm
  · exact min'_le _ _ (mem_image.mpr ⟨a, ha, rfl⟩)
  · obtain ⟨v, hv, hvalue⟩ := mem_image.mp (min'_mem (S.image (d x)) hn)
    rw [← hvalue]
    exact least v hv

theorem nearest_pair_exists {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (S : Finset V) (x : V) (hcard : 2 ≤ S.card) :
    ∃ a b, NearestPair d S x a b := by
  classical
  obtain ⟨a, ha, hfirst⟩ := S.exists_min_image (d x) (card_pos.mp (by omega))
  have hsize := card_erase_add_one ha
  obtain ⟨b, hb, hsecond⟩ := (S.erase a).exists_min_image (d x)
    (card_pos.mp (by omega))
  refine ⟨a, b, ⟨ha, (mem_erase.mp hb).2, (mem_erase.mp hb).1, hfirst, ?_⟩⟩
  intro v hv hneq
  exact hsecond v (mem_erase.mpr ⟨hneq, hv⟩)

theorem nearest_pair_cost {V : Type*} [DecidableEq V]
    {d : V → V → ℝ} {S : Finset V} {x a b : V}
    (pair : NearestPair d S x a b) : nearest d S x = d x a :=
  nearest_eq_of_witness d S x a pair.first_mem pair.first_le

theorem nearest_after_swap {V : Type*} [DecidableEq V]
    {d : V → V → ℝ} {S : Finset V} {x a b : V}
    (pair : NearestPair d S x a b) (m f : V) :
    nearest d (exchange S m f) x =
      min (if a = m then d x b else d x a) (d x f) := by
  classical
  by_cases ham : a = m
  · subst m
    simp only [if_pos rfl]
    by_cases hbf : d x b ≤ d x f
    · rw [min_eq_left hbf]
      apply nearest_eq_of_witness d (exchange S a f) x b
      · exact mem_insert_of_mem (mem_erase.mpr ⟨pair.distinct, pair.second_mem⟩)
      · intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact hbf
        · exact pair.second_le v (mem_erase.mp hv).2 (mem_erase.mp hv).1
    · rw [min_eq_right (le_of_not_ge hbf)]
      apply nearest_eq_of_witness d (exchange S a f) x f (mem_insert_self _ _)
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact le_rfl
      · exact (le_of_not_ge hbf).trans
          (pair.second_le v (mem_erase.mp hv).2 (mem_erase.mp hv).1)
  · simp only [if_neg ham]
    by_cases haf : d x a ≤ d x f
    · rw [min_eq_left haf]
      apply nearest_eq_of_witness d (exchange S m f) x a
      · exact mem_insert_of_mem (mem_erase.mpr ⟨ham, pair.first_mem⟩)
      · intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact haf
        · exact pair.first_le v (mem_erase.mp hv).2
    · rw [min_eq_right (le_of_not_ge haf)]
      apply nearest_eq_of_witness d (exchange S m f) x f (mem_insert_self _ _)
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact le_rfl
      · exact (le_of_not_ge haf).trans (pair.first_le v (mem_erase.mp hv).2)

theorem singleton_change {V : Type*} [DecidableEq V]
    (d : V → V → ℝ) (U : Finset V) (w : V → ℝ) (m f : V) :
    cost d U w (exchange {m} m f) - cost d U w {m} =
      ∑ x ∈ U, w x * (d x f - d x m) := by
  classical
  have hs (v x : V) : nearest d {v} x = d x v :=
    nearest_eq_of_witness d {v} x v (mem_singleton_self v)
      (by
        intro z hz
        have hzv : z = v := mem_singleton.mp hz
        subst z
        exact le_rfl)
  simp only [exchange, erase_singleton, insert_empty_eq, cost, hs]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  ring

end TreeSwap
