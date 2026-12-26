module

public import ContactField.Eliminate

public section

open scoped BigOperators

namespace ContactField

noncomputable section

variable {n : ℕ} {H : Type}

private theorem prior_respects (m : Model n H) :
    ∀ f ∈ m.priorFactors, f.respectsScope := by
  intro f hf
  simp only [Model.priorFactors, List.mem_cons, List.mem_append, List.mem_ofFn,
    List.mem_map, Finset.mem_toList] at hf
  rcases hf with (rfl | ⟨i, rfl⟩) | ⟨e, _, rfl⟩
  · intro x y h
    change m.initial (x 0) = m.initial (y 0)
    rw [h 0 (by simp)]
  · intro x y h
    change m.transition i (x i.castSucc) (x i.succ) =
      m.transition i (y i.castSucc) (y i.succ)
    rw [h i.castSucc (by simp), h i.succ (by simp)]
  · intro x y h
    change m.potential e (x e.1) (x e.2) = m.potential e (y e.1) (y e.2)
    rw [h e.1 (by simp), h e.2 (by simp)]

private theorem data_respects (m : Model n H) :
    ∀ f ∈ m.dataFactors, f.respectsScope := by
  intro f hf
  simp only [Model.dataFactors, List.mem_append, List.mem_ofFn] at hf
  rcases hf with hf | ⟨i, rfl⟩
  · exact prior_respects m f hf
  · intro x y h
    change m.emission i (x i) = m.emission i (y i)
    rw [h i (by simp)]

private theorem prior_product (m : Model n H) (z : Fin (n + 1) → H) :
    factorProduct m.priorFactors z = m.weight z := by
  simp [factorProduct, Model.priorFactors, Model.weight, Model.chainWeight,
    List.map_ofFn, Function.comp_def, ← Fin.prod_ofFn]
  exact (mul_assoc _ _ _).symm

private theorem data_product (m : Model n H) (z : Fin (n + 1) → H) :
    factorProduct m.dataFactors z = m.weight z * ∏ i, m.emission i (z i) := by
  unfold Model.dataFactors factorProduct
  rw [List.map_append, List.prod_append]
  change factorProduct m.priorFactors z * _ = _
  rw [prior_product]
  simp [List.map_ofFn, Function.comp_def, ← Fin.prod_ofFn]

theorem likelihood_ratio [Fintype H] (m : Model n H) :
    m.likelihood = m.evidence / m.normalizer := by
  unfold Model.likelihood Model.hiddenPrior Model.evidence
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  rw [div_mul_eq_mul_div]

theorem likelihood_elimination {n : ℕ} {H : Type} [Fintype H] [Nonempty H]
    (m : Model n H) (_valid : m.valid) (order : List (Fin (n + 1)))
    (complete : completeOrder order) (anchor : Fin (n + 1) → H) :
    factorProduct (finish order m.priorFactors) anchor = m.normalizer ∧
    factorProduct (finish order m.dataFactors) anchor = m.evidence ∧
    m.likelihood = factorProduct (finish order m.dataFactors) anchor /
      factorProduct (finish order m.priorFactors) anchor := by
  have hp := (exact_elimination m.priorFactors order complete (prior_respects m) anchor).1
  have hd := (exact_elimination m.dataFactors order complete (data_respects m) anchor).1
  simp only [partition, prior_product] at hp
  simp only [partition, data_product] at hd
  exact ⟨hp, hd, by rw [hp, hd, likelihood_ratio]; rfl⟩

end

end ContactField
