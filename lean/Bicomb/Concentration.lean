module

public import Bicomb.TailBound

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x : Labels}

theorem below_recursion (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) (k : ℕ) :
    meanCherries p x * belowMass p x k ≤ ((k : ℝ)+1) * belowMass p x (k+1) := by
  have hne : x.Nonempty := Finset.card_pos.mp (by omega)
  let f := fun h => cherries h ≤ k+1
  calc
    _ ≤ ∑ c ∈ x.powersetCard 2, mass p x (fun h => c ∈ h ∧ f h) := by
      rw [mean_eq_sum hp hne, Finset.sum_mul]
      refine Finset.sum_le_sum fun c hc => ?_
      obtain ⟨hsub,h2⟩ := Finset.mem_powersetCard.mp hc
      have hlt : c ⊂ x := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub,fun he => by rw [he] at h2; omega⟩
      have hrem := Finset.sdiff_nonempty.mpr hlt.2
      calc
        _ ≤ mass p x (fun h => c ∈ h) * mass p (x \ c) (fun h => cherries h ≤ k) := by
          apply mul_le_mul_of_nonneg_left _ (mass_bounds hp hne _).1
          rw [← mass_sample hs hrem Finset.sdiff_subset]
          exact mass_mono_binary hp hne fun _ hb h => (cherries_restrict hb Finset.sdiff_subset).trans h
        _ = _ := (eliminate_event (hg x c h2 hlt) (fun h => cherries h ≤ k)).symm
        _ ≤ _ := mass_mono_binary hp hne fun _ hb ⟨hm,ht⟩ =>
          ⟨hm, (deletion_loses_at_most_one hb hm h2).trans (Nat.succ_le_succ ht)⟩
    _ ≤ _ := by
      rw [sum_cherry_mass hp hne, belowMass, mass, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hf : cherries h ≤ k+1
      · simp only [f,hf,ite_true]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) ((hp x hne).1 _)
      · simp only [f,hf,ite_false,mul_zero,le_refl]

/-- Upper tail relative to the mean. -/
theorem upper_concentration (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) {a : ℕ} (ha : 0 < a) (j : ℕ)
    {θ : ℝ} (hθ : meanCherries p x ≤ θ * a) :
    tailMass p x (a+j) ≤ θ^j := by
  have hne : x.Nonempty := Finset.card_pos.mp (by omega)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  apply le_of_mul_le_mul_left _ (pow_pos ha' j)
  refine (tail_steps hp hs hg hx a j).trans ?_
  rw [← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (mean_nonneg hp hne) hθ j

/-- Lower tail relative to the mean. -/
theorem lower_concentration (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) {a j : ℕ}
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hb : (a : ℝ) + j ≤ θ * meanCherries p x) :
    belowMass p x a ≤ θ^j := by
  have hne : x.Nonempty := Finset.card_pos.mp (by omega)
  induction j generalizing a with
  | zero => simpa only [pow_zero, belowMass] using (mass_bounds hp hne (fun h => cherries h ≤ a)).2
  | succ j ih =>
    push_cast at hb
    have e : (a : ℝ) + 1 ≤ θ * meanCherries p x := by linarith
    have f := ih (a := a+1) (by push_cast; linarith)
    have hm : 0 < meanCherries p x := pos_of_mul_pos_right
      (show 0 < θ * meanCherries p x by linarith [Nat.cast_nonneg (α := ℝ) a]) hθ
    apply le_of_mul_le_mul_left _ hm
    calc
      _ ≤ _ := below_recursion hp hs hg hx a
      _ ≤ (θ * meanCherries p x) * θ^j :=
        mul_le_mul e f (mass_bounds hp hne _).1 (by positivity)
      _ = _ := by rw [pow_succ]; ring

end Bicomb
