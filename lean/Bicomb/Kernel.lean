module

public import Bicomb.KernelProduct
public import Bicomb.KernelSums

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p : Law} {W : GroupElimination.Weights} {x c s : Labels}

/-- Recursive splitting with a normalized Pascal kernel gives total mass one. -/
theorem kernel_total (hg : Grounded p) (hk : Kernel p W) (hx : x.Nonempty) :
    ∑ h ∈ trees x, p x h = 1 := by
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    obtain ⟨i,hi⟩ := hx
    have he : ({i} : Labels) ∪ x.erase i = x := by simp [hi]
    by_cases hs : (x.erase i).Nonempty
    · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hs).ne'
      have h := HasChildren.tip_total hk (Finset.notMem_erase i x) hn
        (fun y hy hlt => ih y (he ▸ hlt) hy)
      rw [he] at h
      rw [h]
      obtain ⟨R,hr⟩ := GroupElimination.pascal_representation W
      simpa only [hr] using R.normalized n
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.union_empty] at he
      rw [← he, trees_singleton, Finset.sum_singleton, hg.1 i]

theorem kernel_probability (hg : Grounded p) (hk : Kernel p W) : ProbabilityLaw p := by
  intro x hx
  refine ⟨fun h => ?_, hg.2 x, ?_⟩
  · by_cases hb : Binary x h
    · exact kernel_nonneg hg hk hb
    · exact (hg.2 x h hb).symm.le
  · rw [mass_as_sum (hg.2 x), Finset.filter_true, kernel_total hg hk hx]

/-- The induced clade law obeys the abstract recursion for splitting weights. -/
theorem kernel_clade_union (hp : ProbabilityLaw p) (hk : Kernel p W)
    (hc : c.Nonempty) (hd : Disjoint c s) :
    mass p (c ∪ s) (fun h => c ∈ h) = GroupElimination.clade W c.card s.card := by
  rw [mass_as_sum (hp _ (hc.mono Finset.subset_union_left)).2.1]
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hs).ne'
      rw [HasChildren.clade_sum hk hs hd]
      calc
        _ = ∑ d ∈ s.powerset.erase s, GroupElimination.split W (c.card+d.card) (s.card-d.card) *
            GroupElimination.clade W c.card d.card := by
          refine Finset.sum_congr rfl fun d hds => ?_
          have h := proper_subset_mem hds
          rw [ih d h (Finset.disjoint_of_subset_right h.1 hd),
            binary_total hp (Finset.sdiff_nonempty.mpr h.2), mul_one]
        _ = _ := by
          rw [proper_subset_sum s (fun j => GroupElimination.split W (c.card+j) (s.card-j) *
            GroupElimination.clade W c.card j), hn, GroupElimination.clade]
          exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.union_empty, Finset.card_empty,
        GroupElimination.clade, Finset.filter_eq_self.mpr
          (fun _ hh => binary_root (mem_trees.mp hh)), binary_total hp hc]

theorem kernel_clade (hp : ProbabilityLaw p) (hk : Kernel p W)
    (hc : c.Nonempty) (hcx : c ⊆ x) :
    mass p x (fun h => c ∈ h) = GroupElimination.clade W c.card (x \ c).card := by
  simpa only [Finset.union_sdiff_of_subset hcx] using
    kernel_clade_union hp hk hc (Finset.disjoint_sdiff (t := x))

end Bicomb
