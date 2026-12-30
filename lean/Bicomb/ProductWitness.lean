module

public import Bicomb.RootRate
public import Bicomb.MarkedSplit

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {a b x c : Labels} {t u h : Hierarchy} {p : Law}

theorem recover_children (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    restrictTree (fork a b t u) a = t ∧ restrictTree (fork a b t u) b = u := by
  constructor
  · rw [Shape.restrict_left ht hu hd (Finset.Subset.refl _) (Shape.tips ht),
      restrict_binary_self ht]
  · rw [Shape.fork_comm, Shape.restrict_left hu ht hd.symm (Finset.Subset.refl _) (Shape.tips hu),
      restrict_binary_self hu]

theorem recover_fork (hb : Binary x h) (hc : c ∈ h) (hd : x \ c ∈ h) :
    fork c (x \ c) (restrictTree h c) (restrictTree h (x \ c)) = h := by
  cases hb with
  | leaf i =>
    rw [Finset.mem_singleton] at hc
    simp [hc] at hd
    exact ((Finset.singleton_nonempty i).ne_empty hd.symm).elim
  | @node a b t u ht hu hdis =>
    have he : c ∈ (fork a b t u).filter (fun v => (a ∪ b) \ v ∈ fork a b t u) :=
      Finset.mem_filter.mpr ⟨hc, hd⟩
    rw [complementary_fork ht hu hdis, Finset.mem_insert, Finset.mem_singleton] at he
    obtain ⟨h₁,h₂⟩ := recover_children ht hu hdis
    rcases he with rfl | rfl
    · rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hdis.symm, h₁, h₂]
    · rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hdis, h₁, h₂, Shape.fork_comm]

theorem fork_atom
    (hz : ∀ {x h}, x.Nonempty → ¬ Binary x h → p x h = 0)
    (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    p (a ∪ b) (fork a b t u) = mass p (a ∪ b) (fun h =>
      a ∈ h ∧ b ∈ h ∧ restrictTree h a = t ∧ restrictTree h b = u) := by
  have hc : (a ∪ b) \ a = b := by
    rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
  rw [mass, Finset.sum_eq_single_of_mem _ (binary_clusters (Binary.node ht hu hd))]
  · obtain ⟨h₁,h₂⟩ := recover_children ht hu hd
    exact (ite_eq_left ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (binary_root ht)),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (binary_root hu)),h₁,h₂⟩).symm
  · intro h _ hne
    split
    · rename_i hmem
      by_cases hb : Binary (a ∪ b) h
      · obtain ⟨ha,hb',ht',hu'⟩ := hmem
        have e := recover_fork hb ha (by rw [hc]; exact hb')
        rw [hc,ht',hu'] at e
        exact (hne e.symm).elim
      · exact hz (Shape.tips (Binary.node ht hu hd)) hb
    · rfl

/-- On a specified labelled fork the conditional identity is an atom identity. -/
theorem MarkovBranching.fork_mass (hm : MarkovBranching p)
    (hz : ∀ {x h}, x.Nonempty → ¬ Binary x h → p x h = 0)
    (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    p (a ∪ b) (fork a b t u) = mass p (a ∪ b) (fun h => a ∈ h ∧ b ∈ h) * p a t * p b u := by
  have hs : a ⊂ a ∪ b := by
    obtain ⟨i, hi⟩ := Shape.tips hu
    exact ⟨Finset.subset_union_left, fun h =>
      Finset.disjoint_left.mp hd (h (Finset.mem_union_right _ hi)) hi⟩
  have he := hm _ _ (Shape.tips ht) hs t u
  have hc : (a ∪ b) \ a = b := by
    rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm]
  rw [hc] at he
  exact (fork_atom hz ht hu hd).trans he

/-- A fully supported root-size law with Markov branching is uniform on every label set.
Condition on a split with one additional leaf to compare arbitrary child trees. -/
theorem MarkovBranching.uniform (hm : MarkovBranching p)
    (hz : ∀ {x h}, x.Nonempty → ¬ Binary x h → p x h = 0) (hf : FullSupport p) (hr : RootOnly p)
    (ht : Binary x t) (hu : Binary x u) : p x t = p x u := by
  obtain ⟨i, hi⟩ := x.exists_notMem
  have hd := Finset.disjoint_singleton_right.mpr hi
  have h₁ := hm.fork_mass hz ht (Binary.leaf i) hd
  have h₂ := hm.fork_mass hz hu (Binary.leaf i) hd
  have hn := hf (Binary.node ht (Binary.leaf i) hd)
  rw [h₁] at hn
  have hpos := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn.ne').1).1
  obtain ⟨w, hw⟩ := hr
  rw [hw ht (Binary.leaf i) hd] at h₁
  rw [hw hu (Binary.leaf i) hd] at h₂
  exact mul_left_cancel₀ hpos (mul_right_cancel₀ (hf (Binary.leaf i)).ne' (h₁.symm.trans h₂))

theorem quartet_data :
    Binary quartetLabels balanced ∧ productLaw quartetLabels balanced = 1 / 12 := by
  have hl := Binary.node (Binary.leaf 0) (Binary.leaf 1) (by decide)
  have hr := Binary.node (Binary.leaf 2) (Binary.leaf 3) (by decide)
  refine ⟨?_, Eq.trans ?_ product_four⟩
  · convert Binary.node hl hr (by decide) using 1 <;> decide
  · change _ = productWeight 1 1
    convert product_weights hl hr (by decide) using 2 <;> decide

theorem product_balanced : productLaw quartetLabels balanced = 1 / 12 := quartet_data.2

theorem product_giraffe : productLaw fiveLabels giraffe = 1 / 120 := by
  have e := product_weights quartet_data.1 (Binary.leaf 4) (by decide)
  rw [show quartetLabels ∪ {4} = fiveLabels by decide,
    show fork quartetLabels {4} balanced {{4}} = giraffe by decide,
    show quartetLabels.card = 4 by decide] at e
  norm_num [e, productWeight, Nat.factorial]

theorem product_not_markov : ¬ MarkovBranching productLaw := by
  intro hm
  obtain ⟨a,b,t,u,ht,hu,hd,he,ha,hb⟩ := has_split quartetLabels (i := 0) (j := 2) (by decide)
  have hz : ∀ {x h}, x.Nonempty → ¬ Binary x h → productLaw x h = 0 := by
    intro x h _ hn
    simp [productLaw, hn]
  have hf := Binary.node ht hu hd
  rw [he] at hf
  have e := hm.uniform hz product_full ⟨_, product_weights⟩ quartet_data.1 hf
  rw [product_balanced, ← he, product_weights ht hu hd, ha, hb] at e
  norm_num [productWeight, Nat.factorial] at e

end Bicomb
