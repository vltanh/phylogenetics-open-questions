module

public import Bicomb.KernelFiber
public import Bicomb.ChildJoint

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {c s : Labels} {p q : Law} {v : ℕ → ℕ → ℝ}

theorem proper_subset_sum (s : Labels) (f : ℕ → ℝ) :
    (∑ d ∈ s.powerset.erase s, f d.card) =
      ∑ j : Fin s.card, (s.card.choose j : ℝ) * f j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_powerset.mpr (Finset.Subset.refl s)),
    Finset.sum_powerset, Finset.sum_range_succ, Finset.powersetCard_self, Finset.sum_singleton,
    add_sub_cancel_right, Fin.sum_univ_eq_sum_range (fun j => (s.card.choose j : ℝ) * f j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_powersetCard j s f, nsmul_eq_mul]

theorem proper_subset_mem {d : Labels} (h : d ∈ s.powerset.erase s) : d ⊂ s := by
  obtain ⟨hne, hs⟩ := Finset.mem_erase.mp h
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hs, hne⟩

/-- The clade recursion before normalization of the child laws. -/
theorem HasChildren.clade_sum (hv : HasChildren p q v) (hs : s.Nonempty) (hd : Disjoint c s) :
    (∑ h ∈ (trees (c ∪ s)).filter (fun h => c ∈ h), p (c ∪ s) h) =
    ∑ d ∈ s.powerset.erase s, v (c.card+d.card) (s.card-d.card) *
      (∑ t ∈ (trees (c ∪ d)).filter (fun t => c ∈ t), q (c ∪ d) t) *
      ∑ u ∈ trees (s \ d), q (s \ d) u := by
  rw [clade_fork_sum hs hd]
  refine Finset.sum_congr rfl fun d hds => ?_
  have hd' := (proper_subset_mem hds).1
  obtain ⟨hdis,he⟩ := clade_side_labels hd hd'
  rw [Finset.mul_sum _ _ (v _ _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← he, hv (mem_trees.mp (Finset.mem_filter.mp ht).1) (mem_trees.mp hu) hdis,
    Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hd' hd),
    Finset.card_sdiff_of_subset hd']

private theorem tip_filter {x : Labels} {i : ℕ} (hi : i ∈ x) :
    (trees x).filter (fun h => ({i} : Labels) ∈ h) = trees x :=
  Finset.filter_eq_self.mpr fun _ hh => binary_singleton (mem_trees.mp hh) hi

/-- Once the smaller child laws are normalized, the total mass is the row
sum with one fixed tip on the first side of the split. -/
theorem HasChildren.tip_total (hv : HasChildren p q v) {i n : ℕ} (hi : i ∉ s)
    (hn : s.card = n+1) (hq : ∀ y : Labels, y.Nonempty → y ⊂ {i} ∪ s →
      ∑ h ∈ trees y, q y h = 1) :
    (∑ h ∈ trees ({i} ∪ s), p ({i} ∪ s) h) =
      ∑ j : Fin (n+1), ((n+1).choose j : ℝ) * v ((j:ℕ)+1) (n-j+1) := by
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  have hd := Finset.disjoint_singleton_left.mpr hi
  have hi' : i ∈ ({i} : Labels) ∪ s := Finset.mem_union_left _ (Finset.mem_singleton_self i)
  rw [← tip_filter hi', hv.clade_sum hs hd]
  calc
    _ = ∑ d ∈ s.powerset.erase s, v (d.card+1) (n-d.card+1) := by
      refine Finset.sum_congr rfl fun d hds => ?_
      have hp := proper_subset_mem hds
      obtain ⟨hdis,he⟩ := clade_side_labels hd hp.1
      have hr := Finset.sdiff_nonempty.mpr hp.2
      have htip : i ∈ ({i} : Labels) ∪ d := Finset.mem_union_left _ (Finset.mem_singleton_self i)
      have hl : Finset.Nonempty ({i} ∪ d) := ⟨i, htip⟩
      have h₁ : ({i} : Labels) ∪ d ⊂ {i} ∪ s := by
        rw [← he, Finset.union_comm _ (s \ d)]
        exact clade_proper hr hdis.symm
      have h₂ : s \ d ⊂ {i} ∪ s := by
        rw [← he]
        exact clade_proper hl hdis
      have hlt := Finset.card_lt_card hp
      rw [tip_filter htip, hq _ hl h₁, hq _ hr h₂, mul_one, mul_one, Finset.card_singleton,
        Nat.add_comm 1, show s.card-d.card = n-d.card+1 by omega]
    _ = _ := by
      rw [proper_subset_sum s (fun j => v (j+1) (n-j+1)), hn]

theorem child_normalized (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hv : HasChildren p q v) (n : ℕ) :
    ∑ j : Fin (n+1), ((n+1).choose j : ℝ) * v ((j:ℕ)+1) (n-j+1) = 1 := by
  have hi : n+1 ∉ Finset.range (n+1) := by simp
  rw [← hv.tip_total hi (Finset.card_range _) (fun _ h _ => binary_total hq h)]
  exact binary_total hp (Finset.union_nonempty.mpr (.inl (Finset.singleton_nonempty _)))

end Bicomb
