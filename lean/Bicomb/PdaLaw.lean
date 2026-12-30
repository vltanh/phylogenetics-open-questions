module

public import Bicomb.PdaCount
public import Bicomb.PdaImage

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

theorem pda_vanish (x : Labels) (h : Hierarchy) (hn : ¬ Binary x h) : pdaLaw x h = 0 := by
  simp [pdaLaw, hn]

theorem pda_mass (x : Labels) (E : Hierarchy → Prop) [DecidablePred E] :
    mass pdaLaw x E = ∑ h ∈ (trees x).filter E, pdaLaw x h := by
  rw [mass, ← trees_sum x _ (pda_vanish x)]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases he : E h <;> simp [he]

theorem pda_total {x : Labels} (hx : x.Nonempty) : ∑ t ∈ trees x, pdaLaw x t = 1 := by
  calc
    _ = ∑ _ ∈ trees x, 1 / oddProd (x.card - 1) :=
      Finset.sum_congr rfl fun _ ht => pda_value (mem_trees.mp ht)
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, trees_card hx, mul_one_div,
        div_self (oddProd_pos _).ne']

theorem pda_probability : ProbabilityLaw pdaLaw := by
  intro x hx
  refine ⟨fun h => ?_, pda_vanish x, ?_⟩
  · by_cases hb : Binary x h
    · rw [pda_value hb]
      exact (div_pos one_pos (oddProd_pos _)).le
    · exact (pda_vanish x h hb).symm.le
  · rw [pda_mass, Finset.filter_true, pda_total hx]

theorem pda_joint_union {s c : Labels} (hs : s.Nonempty) (hc : c.Nonempty)
    (hd : Disjoint s c) (t : Hierarchy) :
    mass pdaLaw (s ∪ c) (fun h => c ∈ h ∧ restrictTree h s = t) =
      (oddProd (c.card - 1) * oddProd s.card / oddProd (s.card + c.card - 1)) * pdaLaw s t := by
  rw [pda_mass]
  by_cases ht : Binary s t
  · rw [graft_sum ht hd, pda_value ht]
    calc
      _ = ∑ _ ∈ trees c, ∑ _ ∈ t, 1 / oddProd (s.card + c.card - 1) := by
        refine Finset.sum_congr rfl fun _ hg => Finset.sum_congr rfl fun _ hu => ?_
        rw [pda_value (binary_graft ht (mem_trees.mp hg) hd hu),
          Finset.card_union_of_disjoint hd]
      _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          trees_card hc, binary_size ht, oddProd_step (Finset.card_pos.mpr hs)]
        field_simp [(oddProd_pos (s.card - 1)).ne', (oddProd_pos (s.card + c.card - 1)).ne']
  · rw [pda_vanish s t ht, mul_zero]
    apply Finset.sum_eq_zero
    intro h hh
    obtain ⟨hh₁,_,rfl⟩ := Finset.mem_filter.mp hh
    exact (ht (binary_restrict (mem_trees.mp hh₁) Finset.subset_union_left hs)).elim

theorem pda_joint (x c : Labels) (hc : c.Nonempty) (hcx : c ⊂ x) (t : Hierarchy) :
    mass pdaLaw x (fun h => c ∈ h ∧ restrictTree h (x \ c) = t) =
      (oddProd (c.card - 1) * oddProd (x \ c).card / oddProd (x.card - 1)) * pdaLaw (x \ c) t := by
  have hs := Finset.sdiff_nonempty.mpr hcx.2
  simpa only [Finset.sdiff_union_of_subset hcx.1, Finset.card_sdiff_add_card_eq_card hcx.1] using
    pda_joint_union hs hc Finset.disjoint_sdiff.symm t

/-- The probability of a prescribed proper clade under the uniform law. -/
theorem pda_clade_mass (x c : Labels) (hc : c.Nonempty) (hcx : c ⊂ x) :
    mass pdaLaw x (fun h => c ∈ h) =
      oddProd (c.card - 1) * oddProd (x \ c).card / oddProd (x.card - 1) := by
  rw [pda_mass, trees_fiber_sdiff hcx]
  calc
    _ = ∑ t ∈ trees (x \ c),
        (oddProd (c.card - 1) * oddProd (x \ c).card / oddProd (x.card - 1)) *
          pdaLaw (x \ c) t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← pda_mass, pda_joint x c hc hcx t]
    _ = _ := by rw [← Finset.mul_sum, pda_total (Finset.sdiff_nonempty.mpr hcx.2), mul_one]

theorem pda_elimination : AllElimination pdaLaw := by
  intro x c hc hcx
  rw [Eliminate, pda_clade_mass x c hc hcx]
  exact ⟨div_pos (mul_pos (oddProd_pos _) (oddProd_pos _)) (oddProd_pos _),
    pda_joint x c hc hcx⟩

theorem pda_sampling : SamplingConsistent pdaLaw :=
  all_sampling pda_probability pda_elimination

end Bicomb
