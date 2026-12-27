module

public import CoopMinimumFaces.Distance

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {g : PlaneMap} {a b u v : Finset ℕ}

def edgeCharge (u : Finset ℕ) (e : WeightedEdge) : ℚ :=
  if (e.left ∈ u ∧ e.right ∉ u) ∨ (e.left ∉ u ∧ e.right ∈ u) then e.weight else 0

theorem cut_eq_total (g : PlaneMap) (u : Finset ℕ) :
    cutCost g u = total (edgeCharge u) g.edges := by
  unfold cutCost total
  induction g.edges with
  | nil => simp
  | cons e l ih =>
    simp only [List.filter_cons]
    split
    · rename_i h
      simp only [List.map_cons, List.sum_cons, ih, edgeCharge, ite_eq_left (of_decide_eq_true h)]
    · rename_i h
      simp only [List.map_cons, List.sum_cons, ih, edgeCharge, ite_eq_right (mt decide_eq_true h),
        zero_add]

theorem submodular_charge {e : WeightedEdge} (h : 0 ≤ e.weight) (u v : Finset ℕ) :
    edgeCharge (u ∩ v) e + edgeCharge (u ∪ v) e ≤ edgeCharge u e + edgeCharge v e := by
  by_cases h1 : e.left ∈ u <;> by_cases h2 : e.left ∈ v <;>
    by_cases h3 : e.right ∈ u <;> by_cases h4 : e.right ∈ v <;> simp [edgeCharge, *]

theorem submodular_cut (h : nonnegative g) (u v : Finset ℕ) :
    cutCost g (u ∩ v) + cutCost g (u ∪ v) ≤ cutCost g u + cutCost g v := by
  simp only [cut_eq_total, total]
  unfold nonnegative at h
  revert h
  induction g.edges with
  | nil => simp
  | cons e l ih =>
    intro h
    have he := submodular_charge (h e (by simp)) u v
    specialize ih (fun a ha => h a (List.mem_cons_of_mem e ha))
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem feasibleSide.inter_union (ab : a ⊆ b) (hu : feasibleSide g a u)
    (hv : feasibleSide g b v) :
    feasibleSide g a (u ∩ v) ∧ feasibleSide g b (u ∪ v) := by
  obtain ⟨hus, rfl⟩ := hu
  obtain ⟨hvs, rfl⟩ := hv
  refine ⟨⟨inter_subset_left.trans hus, ?_⟩, union_subset hus hvs, ?_⟩ <;> grind

theorem uncross (h : nonnegative g) (ab : a ⊆ b) (hu : cheapestSide g a u)
    (hv : cheapestSide g b v) :
    cheapestSide g a (u ∩ v) ∧ cheapestSide g b (u ∪ v) := by
  obtain ⟨hi, hj⟩ := hu.1.inter_union ab hv.1
  have hi' := hu.2 _ hi
  have hj' := hv.2 _ hj
  have hsub := submodular_cut h u v
  exact ⟨⟨hi, fun t ht => le_trans (by linarith) (hu.2 t ht)⟩, hj,
    fun t ht => le_trans (by linarith) (hv.2 t ht)⟩

def sidePool (g : PlaneMap) (a : Finset ℕ) :=
  g.vertices.powerset.filter fun u => feasibleSide g a u

@[simp] theorem mem_sidePool : u ∈ sidePool g a ↔ feasibleSide g a u := by
  unfold sidePool
  rw [mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

theorem cheapest_exists (hg : g.terminals.toFinset ⊆ g.vertices)
    (ha : a ⊆ g.terminals.toFinset) : ∃ u, cheapestSide g a u := by
  have hn : (sidePool g a).Nonempty :=
    ⟨a, mem_sidePool.mpr ⟨ha.trans hg, inter_eq_left.mpr ha⟩⟩
  obtain ⟨u, hu, hm⟩ := exists_min_image _ (cutCost g) hn
  exact ⟨u, mem_sidePool.mp hu, fun v hv => hm v (mem_sidePool.mpr hv)⟩

theorem minimal_exists (w : nonnegative g) (hg : g.terminals.toFinset ⊆ g.vertices)
    (ha : a ⊆ g.terminals.toFinset) : ∃ u, minimalCheapest g a u := by
  obtain ⟨v, hv⟩ := cheapest_exists hg ha
  let S := (sidePool g a).filter (cheapestSide g a)
  have mem : ∀ u, u ∈ S ↔ cheapestSide g a u := fun _ =>
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_sidePool.mpr h.1, h⟩⟩
  obtain ⟨u, hu, hm⟩ := exists_min_image S card ⟨v, (mem _).mpr hv⟩
  have hcu := (mem _).mp hu
  refine ⟨u, hcu, fun t ht => ?_⟩
  have hi := (uncross w (Subset.refl _) hcu ht).1
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (hm _ ((mem _).mpr hi)))

theorem minimal_nested (w : nonnegative g) (ab : a ⊆ b) (hu : minimalCheapest g a u)
    (hv : minimalCheapest g b v) : u ⊆ v :=
  (hu.2 _ (uncross w ab hu.1 hv.1).1).trans inter_subset_right

end
end CoopMinimumFaces
