module

public import LeafBudget.Hierarchy

@[expose] public section
namespace LeafBudget

theorem score_le_mass {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (S : Finset ℕ) (H : Finset (Finset ℕ)) :
    score I t w S H ≤ mass I t w S := by
  classical
  unfold score mass
  apply Finset.sum_le_sum
  intro i hi
  by_cases hd : Displays S H (t i)
  · simp [hd, hd.1]
  · simp only [hd, ite_false]
    split_ifs
    · exact hw i hi
    · exact le_rfl

theorem compatible_restriction_score {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) {U S : Finset ℕ}
    {H : Finset (Finset ℕ)} (hcompat : Compatible I t U H) (hSU : S ⊆ U) :
    score I t w S (restrict H S) = mass I t w S := by
  classical
  unfold score mass
  apply Finset.sum_congr rfl
  intro i hi
  have hd : Displays S (restrict H S) (t i) ↔ support (t i) ⊆ S := by
    rw [restriction_display hSU]
    exact and_iff_left (hcompat.2 i hi).2
  simp only [hd]

theorem compatible_budget_threshold {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {U : Finset ℕ} {H : Finset (Finset ℕ)} (hcompat : Compatible I t U H)
    (k : ℕ) (b : ℚ) :
    (∃ S K, BudgetFeasible U k S ∧ TreeOn S K ∧ b ≤ score I t w S K) ↔
    ∃ S, BudgetFeasible U k S ∧ b ≤ mass I t w S := by
  constructor
  · rintro ⟨S, K, hS, hK, hb⟩
    exact ⟨S, hS, le_trans hb (score_le_mass I t w hw S K)⟩
  · rintro ⟨S, hS, hb⟩
    refine ⟨S, restrict H S, hS, restriction_tree hcompat.1 hS.2.2 hS.1, ?_⟩
    rw [compatible_restriction_score I t w hcompat hS.1]
    exact hb

theorem compatible_optimizer {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hcompat : Compatible I t U H) (k : ℕ) (hS : BudgetFeasible U k S)
    (hmax : ∀ A, BudgetFeasible U k A → mass I t w A ≤ mass I t w S) :
    TreeOn S (restrict H S) ∧
    ∀ A K, BudgetFeasible U k A → TreeOn A K →
      score I t w A K ≤ score I t w S (restrict H S) := by
  refine ⟨restriction_tree hcompat.1 hS.2.2 hS.1, ?_⟩
  intro A K hA hK
  rw [compatible_restriction_score I t w hcompat hS.1]
  exact le_trans (score_le_mass I t w hw A K) (hmax A hA)

theorem hypergraph_realization {ι : Type*} (I : Finset ι)
    (a b c : ι → ℕ) (U : Finset ℕ) (hU : U.Nonempty)
    (hlabels : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U ∧ c i ∈ U)
    (horder : ∀ i ∈ I, a i < b i ∧ b i < c i) :
    Compatible I (fun i => ⟨b i, c i, a i⟩) U (caterpillar U) := by
  refine ⟨caterpillar_tree hU, ?_⟩
  intro i hi
  obtain ⟨ha, hb, hc⟩ := hlabels i hi
  obtain ⟨hab, hbc⟩ := horder i hi
  refine ⟨⟨ne_of_lt hbc, ne_of_gt hab, ne_of_gt (lt_trans hab hbc)⟩, ?_⟩
  exact caterpillar_display ha hb hc hab hbc

theorem oriented_support (a b c : ℕ) :
    support (⟨b, c, a⟩ : Triplet) = ({a, b, c} : Finset ℕ) := by
  ext x
  simp only [support, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem support_unique {t u : Triplet} (h : support t ≠ support u) : t ≠ u := by
  intro heq
  exact h (congrArg support heq)

theorem orientation_mass {ι : Type*} (I : Finset ι) (a b c : ι → ℕ)
    (w : ι → ℚ) (S : Finset ℕ) :
    mass I (fun i => ⟨b i, c i, a i⟩) w S =
      hyperMass I (fun i => {a i, b i, c i}) w S := by
  classical
  unfold mass hyperMass
  apply Finset.sum_congr rfl
  intro i hi
  rw [oriented_support]

theorem weighted_transfer {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) {U S A : Finset ℕ} {H : Finset (Finset ℕ)}
    (hcompat : Compatible I t U H) (hSU : S ⊆ U)
    (r : ℚ) (happrox : r * mass I t w A ≤ mass I t w S) :
    r * mass I t w A ≤ score I t w S (restrict H S) := by
  rw [compatible_restriction_score I t w hcompat hSU]
  exact happrox

end LeafBudget
