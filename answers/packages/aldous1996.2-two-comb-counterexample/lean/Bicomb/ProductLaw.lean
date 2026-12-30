module

public import Bicomb.RootConstruction

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {x s c : Labels} {t g : Hierarchy}

theorem table_sampling (r : RootArray) : SamplingConsistent (tableLaw r) := by
  have hp := table_probability r
  refine sampling_from_singleton hp fun x c hc hcx => ?_
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
  refine (elimination_of_joint hp (Finset.singleton_nonempty i) hcx one_pos ?_).2
  intro t ht
  rw [one_mul]
  have e := joint_by_grafting hp (Finset.singleton_nonempty i) hcx ht
    (d := tableLaw r (x \ {i}) t)
  rw [Finset.card_singleton,Nat.sub_self,oddProd_zero,one_mul] at e
  refine e fun g hg => ?_
  have he : g = {{i}} := by simpa [trees_singleton] using mem_trees.mpr hg
  subst g
  have a := RootWeights.tip (r := r) (table_weights r) (leaf_mass hp) ht
    (i := i) (by simp)
  rwa [Finset.sdiff_union_of_subset hcx.1] at a

theorem product_insert (ht : Binary s t) (hg : Binary c g) (hd : Disjoint s c) :
    (∑ v ∈ t, productLaw (s ∪ c) (graft t c v g)) =
      productRate s.card c.card * productLaw s t := by
  have hc := positive_size hg
  cases ht with
  | leaf i =>
    rw [Finset.sum_singleton,graft_root (Binary.leaf i),product_weights (Binary.leaf i) hg hd,
      leaf_mass product_probability,Finset.card_singleton,mul_one,Nat.sub_self,productRate_leaf hc]
  | node ht hu hd' =>
    rw [product_weights.insertion ht hu hd' hg hd,product_weights ht hu hd',product_inserted _ _ _ hc,
      root_card ht hu hd']

theorem product_joint (hc : c.Nonempty) (hcx : c ⊂ x)
    (ht : Binary (x \ c) t) :
    mass productLaw x (fun h => c ∈ h ∧ restrictTree h (x \ c) = t) =
      oddProd (c.card-1) * productRate (x \ c).card c.card * productLaw (x \ c) t := by
  rw [mul_assoc]
  apply joint_by_grafting product_probability hc hcx ht
  intro g hg
  have a := product_insert ht hg (Finset.sdiff_disjoint)
  rwa [Finset.sdiff_union_of_subset hcx.1] at a

theorem product_clade (hc : c.Nonempty) (hcx : c ⊂ x) :
    mass productLaw x (fun h => c ∈ h) =
      oddProd (c.card-1) * productRate (x \ c).card c.card ∧
    Eliminate productLaw x c :=
  elimination_of_joint product_probability hc hcx
    (mul_pos (oddProd_pos _) (productRate_pos
      (Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hcx.2)) (Finset.card_pos.mpr hc)))
    (fun _ ht => product_joint hc hcx ht)

theorem product_elimination : AllElimination productLaw :=
  fun _ _ hc hcx => (product_clade hc hcx).2

theorem product_sampling : SamplingConsistent productLaw :=
  all_sampling product_probability product_elimination

/-- Conditional on the clade and a specified survivor, the interior is uniform. -/
theorem product_clade_trees (hc : c.Nonempty) (hcx : c ⊂ x) (g t : Hierarchy) :
    mass productLaw x (fun h => c ∈ h ∧ restrictTree h c = g ∧ restrictTree h (x \ c) = t) =
      mass productLaw x (fun h => c ∈ h) * pdaLaw c g * productLaw (x \ c) t := by
  have hp := product_probability
  have hx := hc.mono hcx.1
  have hs := Finset.sdiff_nonempty.mpr hcx.2
  by_cases ht : Binary (x \ c) t
  · by_cases hg : Binary c g
    · rw [(product_clade hc hcx).1,pda_value hg,mass_as_sum (hp x hx).2.1]
      let f := fun h => if restrictTree h c = g then productLaw x h else 0
      have e : (∑ h ∈ (trees x).filter (fun h => c ∈ h ∧ restrictTree h c = g ∧
          restrictTree h (x \ c) = t), productLaw x h) =
          ∑ h ∈ (trees x).filter (fun h => c ∈ h ∧ restrictTree h (x \ c) = t), f h := by
        rw [Finset.sum_filter,Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases he : restrictTree h c = g <;> simp [f,he]
      rw [e,graft_sum_sdiff hcx.1 ht,Finset.sum_eq_single_of_mem g (mem_trees.mpr hg) (by
        intro v hv hn
        exact Finset.sum_eq_zero fun u _ => by simp [f,
          graft_inside ht (mem_trees.mp hv) Finset.sdiff_disjoint,hn])]
      have a := product_insert ht hg Finset.sdiff_disjoint
      rw [Finset.sdiff_union_of_subset hcx.1] at a
      simp only [f,graft_inside ht hg Finset.sdiff_disjoint,ite_true,a]
      have hd := oddProd_pos (c.card-1)
      field_simp
    · rw [pdaLaw,ite_eq_right hg,mul_zero,zero_mul]
      apply Finset.sum_eq_zero
      intro h _
      by_cases hb : Binary x h
      · have hn : restrictTree h c ≠ g := fun e => hg (e ▸ binary_restrict hb hcx.1 hc)
        simp [hn]
      · simp [(hp _ hx).2.1 h hb]
  · rw [(hp _ hs).2.1 _ ht,mul_zero]
    apply Finset.sum_eq_zero
    intro h _
    by_cases hb : Binary x h
    · have hn : restrictTree h (x \ c) ≠ t := fun e => ht (e ▸ binary_restrict hb Finset.sdiff_subset hs)
      simp [hn]
    · simp [(hp _ hx).2.1 h hb]

end Bicomb
