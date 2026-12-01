module
public import DependentQuartets.CyclicMarks
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

abbrev SizedSubset (b d : ℕ) := {s : Finset (Fin b) // s.card = d}

def subsetPermutation {b d : ℕ} (π : Equiv.Perm (Fin b)) : SizedSubset b d ≃ SizedSubset b d where
  toFun s := ⟨s.val.image π, by rw [Finset.card_image_of_injective _ π.injective]; exact s.property⟩
  invFun s := ⟨s.val.image π.symm, by rw [Finset.card_image_of_injective _ π.symm.injective]; exact s.property⟩
  left_inv s := by apply Subtype.ext; simp [Finset.image_image,Function.comp_def]
  right_inv s := by apply Subtype.ext; simp [Finset.image_image,Function.comp_def]

theorem mem_subsetPermutation {b d : ℕ} (π : Equiv.Perm (Fin b)) (s : SizedSubset b d) (i : Fin b) :
    i ∈ (subsetPermutation π s).val ↔ π.symm i ∈ s.val := by
  change i ∈ s.val.image π ↔ _
  constructor
  · intro h
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
    have eq : j = π.symm i := by rw [← hji,π.symm_apply_apply]
    simpa [← eq] using hj
  · intro h
    exact Finset.mem_image.mpr ⟨π.symm i,h,π.apply_symm_apply i⟩

theorem subset_members_equal (b d : ℕ) (i j : Fin b) :
    (∑ s : SizedSubset b d, if i ∈ s.val then (1:ℝ) else 0) =
      ∑ s : SizedSubset b d, if j ∈ s.val then (1:ℝ) else 0 := by
  apply Fintype.sum_equiv (subsetPermutation (Equiv.swap i j))
  intro s
  simp [mem_subsetPermutation]

theorem subset_member_total (b d : ℕ) (i : Fin b) :
    (b:ℝ)*(∑ s : SizedSubset b d, if i ∈ s.val then (1:ℝ) else 0) =
      (Fintype.card (SizedSubset b d):ℝ)*d := by
  have inner (s : SizedSubset b d) : (∑ j : Fin b, if j ∈ s.val then (1:ℝ) else 0) = d := by
    simpa using (congrArg (fun n : ℕ => (n:ℝ)) s.property)
  calc
    _ = ∑ j : Fin b, ∑ s : SizedSubset b d, if j ∈ s.val then (1:ℝ) else 0 := by
      simp_rw [← subset_members_equal b d i]
      simp
    _ = ∑ s : SizedSubset b d, ∑ j : Fin b, if j ∈ s.val then (1:ℝ) else 0 := Finset.sum_comm
    _ = _ := by simp_rw [inner]; simp

def uniformSubsets (b d : ℕ) (hd : d ≤ b) : Law (SizedSubset b d) := by
  letI : Nonempty (SizedSubset b d) := ⟨⟨Finset.univ.filter (fun i : Fin b => i.val < d),fin_count_lt b d hd⟩⟩
  exact Law.uniform

theorem uniformSubsets_mass (b d : ℕ) (hd : d ≤ b) (s : SizedSubset b d) :
    (uniformSubsets b d hd).mass s = 1/(Fintype.card (SizedSubset b d):ℝ) := rfl

theorem uniform_subset_marginal (b d : ℕ) (positive : 0 < b) (hd : d ≤ b) (i : Fin b) :
    (∑ s : SizedSubset b d, if i ∈ s.val then (uniformSubsets b d hd).mass s else 0) = (d:ℝ)/b := by
  letI : Nonempty (SizedSubset b d) := ⟨⟨Finset.univ.filter (fun i : Fin b => i.val < d),fin_count_lt b d hd⟩⟩
  have cardpos : 0 < (Fintype.card (SizedSubset b d):ℝ) := by exact_mod_cast Fintype.card_pos
  have bpos : 0 < (b:ℝ) := by exact_mod_cast positive
  have h := subset_member_total b d i
  have rewrite (s : SizedSubset b d) :
      (if i ∈ s.val then (uniformSubsets b d hd).mass s else 0) =
      (if i ∈ s.val then (1:ℝ) else 0)/(Fintype.card (SizedSubset b d):ℝ) := by
    by_cases hs : i ∈ s.val <;> simp [hs,uniformSubsets_mass]
  simp_rw [rewrite]
  rw [← Finset.sum_div]
  apply (div_eq_div_iff cardpos.ne' bpos.ne').2
  nlinarith

end DependentQuartets
