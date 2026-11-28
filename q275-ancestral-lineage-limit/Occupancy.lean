import Mathlib

/-! Finite independent uniform endpoints at a cut, conditioned on edge count.
Counts are over all m^y allocations of y labeled edges to m extant lineages. -/
namespace AncestralLineages
open Finset
abbrev Allocation (m y : ℕ) := Fin y → Fin m
def occupied {m y : ℕ} (a : Allocation m y) : Finset (Fin m) := univ.image a

private def avoidEquiv {m y : ℕ} (s : Finset (Fin m)) :
    {a : Allocation m y // Disjoint (occupied a) s} ≃ (Fin y → ↥(sᶜ)) where
  toFun a k := ⟨a.val k, mem_compl.mpr (fun h => Finset.disjoint_left.mp a.property
    (mem_image.mpr ⟨k,mem_univ _,rfl⟩) h)⟩
  invFun f := ⟨fun k => (f k).val, Finset.disjoint_left.mpr (by
    intro i hi hs
    obtain ⟨k,-,rfl⟩ := mem_image.mp hi
    exact (mem_compl.mp (f k).property) hs)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem void_allocations (m y : ℕ) (s : Finset (Fin m)) :
    (univ.filter (fun a : Allocation m y => Disjoint (occupied a) s)).card = (m-s.card)^y := by
  have hh := Fintype.card_congr (avoidEquiv (y:=y) s)
  rw [Fintype.card_fun,Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_subtype] at hh
  exact hh

theorem total_occupancy (m y : ℕ) :
    (∑ a : Allocation m y, (occupied a).card) + m*(m-1)^y = m*(m^y) := by
  classical
  have hvoid (i : Fin m) : (univ.filter (fun a : Allocation m y => i ∉ occupied a)).card = (m-1)^y := by
    simpa only [Finset.disjoint_singleton_right,card_singleton] using void_allocations m y {i}
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (a : Allocation m y) (i : Fin m) => i ∈ occupied a) (s:=univ) (t:=univ)
  simp only [bipartiteAbove,Finset.filter_mem_eq_inter,Finset.univ_inter,bipartiteBelow] at hcount
  have hcom (i : Fin m) : (univ.filter (fun a : Allocation m y => i ∈ occupied a)).card
      + (m-1)^y = m^y := by
    rw [← hvoid i,Finset.filter_card_add_filter_neg_card_eq_card]
    simp
  rw [hcount]
  calc _ = ∑ i : Fin m, ((univ.filter (fun a : Allocation m y => i ∈ occupied a)).card + (m-1)^y) := by
             rw [Finset.sum_add_distrib]; simp
       _ = ∑ _ : Fin m, m^y := by simp_rw [hcom]
       _ = _ := by simp

/-- Joint vacancies are negatively correlated under independent uniform placement. -/
theorem two_void_count_bound (m y : ℕ) (i j : Fin m) (hij : i≠j) :
    (univ.filter (fun a : Allocation m y => Disjoint (occupied a) {i,j})).card * m^y ≤
    ((univ.filter (fun a : Allocation m y => Disjoint (occupied a) {i})).card) *
    ((univ.filter (fun a : Allocation m y => Disjoint (occupied a) {j})).card) := by
  simp only [void_allocations,Finset.card_pair hij, Finset.card_singleton,← mul_pow]
  apply Nat.pow_le_pow_left
  have hm : 2 ≤ m := by by_contra! hh; have := i.isLt; have := j.isLt; exact hij (Fin.ext (by omega))
  have h0 : m-1+1=m := by omega
  have h1 : m-2+1=m-1 := by omega
  nlinarith

end AncestralLineages
