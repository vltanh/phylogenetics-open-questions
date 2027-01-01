module

public import HammingPartitions.Packing
public import HammingPartitions.Tree

@[expose] public noncomputable section

namespace HammingPartitions

/-- The same simulation kernel applies with arbitrarily short terminal edges
when leaf parents have bounded multiplicity and incoming refreshes.
Paper `ext:paths`. -/
theorem internal_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
    ∀ (e : ℕ) (path : Paths n e) (u : Fin e → ℝ), (∀ a, u a ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (leaf parent : Fin n → Fin e) (τ : ℝ) (d : ℕ), 0 < τ → τ ≤ 1 → 0 < d →
      (∀ i, ∃ B, path i = leaf i :: parent i :: B) →
      (∀ i j, leaf i ∈ path j → i = j) →
      (∀ i j, parent i ∈ path j → parent i ≤ parent j) →
      (∀ i, τ ≤ u (parent i)) →
      (∀ a, (Finset.univ.filter fun i => parent i = a).card ≤ d) →
      let p := iid k (columnLaw path u r)
      law p ∧ mass p (fun x => ¬ identified x) ≤ errorBound (n / d) k r ((τ / r) ^ 2) ∧
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound (n / d) k r ((τ / r) ^ 2) := by
  obtain ⟨K,hK,h⟩ := tree_experiment n k r hk hr
  refine ⟨K,hK,?_⟩
  intro e path u hu leaf parent τ d hτ h1 hd hp hl ha hf hmul
  obtain ⟨m,order,hm,ho⟩ := parent_paths path u hu leaf parent τ d hp hl ha hf hmul
  obtain ⟨hw,hi,hg⟩ := h e path u hu m order τ hτ h1 ho
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hh : 0 ≤ 1 - (τ / (r : ℝ)) ^ 2 / 2 := by
    have hle : τ / (r : ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith : (0 : ℝ) < r)]; linarith
    linarith [pow_le_one₀ (by positivity : 0 ≤ τ / (r : ℝ)) hle (n := 2)]
  have hmd : n / d ≤ m := by
    have h' : n / d ≤ d * m / d := Nat.div_le_div_right hm
    rwa [Nat.mul_div_cancel_left _ hd] at h'
  have he : errorBound m k r ((τ / r) ^ 2) ≤ errorBound (n / d) k r ((τ / r) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (4 / ((τ / (r : ℝ)) ^ 2)) ^ (k * r))
    exact pow_le_pow_of_le_one hh (sub_le_self _ (by positivity)) hmd
  exact ⟨hw, hi.trans he, fun loss h' => (hg loss h').trans he⟩

end HammingPartitions
