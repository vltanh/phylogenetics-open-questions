module

public import Bicomb.Offspring

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

theorem oddProd_eq_odd (n : ℕ) : oddProd n = GroupElimination.odd n := by
  induction n with
  | zero => exact oddProd_zero
  | succ n ih => rw [oddProd_succ, ih, GroupElimination.odd_succ, mul_comm]

theorem pda_kernel : Kernel pdaLaw GroupElimination.pda := by
  intro a b t u ht hu hd
  rw [pda_value (Binary.node ht hu hd), pda_value ht, pda_value hu,
    Finset.card_union_of_disjoint hd, GroupElimination.pda_split (positive_size ht) (positive_size hu)]
  simp only [oddProd_eq_odd]
  field_simp [GroupElimination.odd_ne]

/-- The number of choices for the labelled child trees converts a per-tree
probability into the probability of a prescribed root split. -/
theorem RootWeights.children {p : Law} {w : ℕ → ℕ → ℝ} (hw : RootWeights p w) :
    HasChildren p pdaLaw (fun i j => w (i-1) (j-1) * oddProd (i-1) * oddProd (j-1)) := by
  intro a b t u ht hu hd
  rw [hw ht hu hd, pda_value ht, pda_value hu]
  field_simp [(oddProd_pos _).ne']

theorem product_children : ∃ v, HasChildren productLaw pdaLaw v :=
  ⟨fun i j => productWeight (i-1) (j-1) * oddProd (i-1) * oddProd (j-1),
    product_weights.children⟩

private def yuleProduct (t : Hierarchy) : ℕ :=
  ∏ a ∈ t.filter (fun a => 1 < a.card), (a.card - 1)

private theorem yuleProduct_fork {a b : Labels} {t u : Hierarchy}
    (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    yuleProduct (fork a b t u) =
      (a.card + b.card - 1) * (yuleProduct t * yuleProduct u) := by
  have ha := positive_size ht
  have hb := positive_size hu
  have hn : 1 < (a ∪ b).card := by rw [Finset.card_union_of_disjoint hd]; omega
  unfold yuleProduct fork
  rw [Finset.filter_insert, ite_eq_left hn, Finset.prod_insert (by
    exact fun h => root_notMem_children ht hu hd (Finset.mem_filter.mp h).1),
    Finset.card_union_of_disjoint hd, Finset.filter_union,
    Finset.prod_union (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (child_disjoint ht hu hd)))]

private theorem yule_value {a : Labels} {t : Hierarchy} (ht : Binary a t) :
    yuleLaw a t = 2 ^ (a.card-1) / (GroupElimination.fac a.card * yuleProduct t) := by
  simp [yuleLaw, ht, GroupElimination.fac, yuleProduct]

theorem yule_grounded : Grounded yuleLaw := by
  constructor
  · intro i
    simp [yuleLaw, Binary.leaf, Finset.filter_singleton]
  · intro x h hn
    simp [yuleLaw, hn]

theorem yule_kernel : Kernel yuleLaw GroupElimination.yule := by
  intro a b t u ht hu hd
  have ha := positive_size ht
  have hb := positive_size hu
  rw [yule_value (Binary.node ht hu hd), yuleProduct_fork ht hu hd, yule_value ht,
    yule_value hu, GroupElimination.yule_split ha hb, Finset.card_union_of_disjoint hd,
    show a.card + b.card - 1 = (a.card - 1) + (b.card - 1) + 1 by omega]
  rw [pow_succ, pow_add, ← show a.card + b.card - 1 =
    (a.card - 1) + (b.card - 1) + 1 by omega, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [div_mul_div_comm, div_mul_div_comm]
  field_simp [GroupElimination.fac_ne]

end Bicomb
