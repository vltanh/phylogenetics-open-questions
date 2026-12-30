module

public import Bicomb.Tail

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x : Labels}

/-- A prescribed cherry costs at most one cherry on deletion. Summing the
factorization for each possible pair gives an upper recursion for the tail. -/
theorem tail_upper (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) (k : ℕ) :
    ((k : ℝ)+1) * tailMass p x (k+1) ≤ meanCherries p x * tailMass p x k := by
  have hne : x.Nonempty := Finset.card_pos.mp (by omega)
  let f := fun h => k+1 ≤ cherries h
  calc
    _ ≤ expect p x (fun h => @ite ℝ (f h) (Classical.propDecidable _) (cherries h : ℝ) 0) := by
      rw [tailMass, mass, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      by_cases hf : k+1 ≤ cherries h
      · simp only [f, hf, ite_true]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hf) ((hp x hne).1 _)
      · simp only [f,hf,ite_false,mul_zero,le_refl]
    _ = _ := (sum_cherry_mass hp hne f).symm
    _ ≤ _ := by
      rw [mean_eq_sum hp hne, Finset.sum_mul]
      refine Finset.sum_le_sum fun c hc => ?_
      obtain ⟨hsub, h2⟩ := Finset.mem_powersetCard.mp hc
      have hlt : c ⊂ x := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun he => by rw [he] at h2; omega⟩
      have hrem := Finset.sdiff_nonempty.mpr hlt.2
      calc
        _ ≤ mass p x (fun h => c ∈ h ∧ k ≤ cherries (restrictTree h (x \ c))) := by
          refine mass_mono_binary hp hne fun h hb ⟨hm,hk⟩ => ⟨hm, ?_⟩
          have hd := deletion_loses_at_most_one hb hm h2
          change k+1 ≤ cherries h at hk
          omega
        _ = _ := eliminate_event (hg x c h2 hlt) (fun h => k ≤ cherries h)
        _ ≤ _ := mul_le_mul_of_nonneg_left (tail_subset hp hs hrem Finset.sdiff_subset k)
          (mass_bounds hp hne _).1

theorem tail_factorial (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) (k : ℕ) :
    (k.factorial : ℝ) * tailMass p x k ≤ meanCherries p x ^ k := by
  have hne : x.Nonempty := Finset.card_pos.mp (by omega)
  induction k with
  | zero => simpa [tailMass] using (hp _ hne).2.2.le
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
    calc
      _ = k.factorial * (((k : ℝ)+1) * tailMass p x (k+1)) := by ring
      _ ≤ k.factorial * (meanCherries p x * tailMass p x k) :=
        mul_le_mul_of_nonneg_left (tail_upper hp hs hg hx k) (by positivity)
      _ = meanCherries p x * ((k.factorial : ℝ) * tailMass p x k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (mean_nonneg hp hne)

theorem tail_steps (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) (k j : ℕ) :
    (k : ℝ)^j * tailMass p x (k+j) ≤ meanCherries p x ^ j := by
  have hne : x.Nonempty := Finset.card_pos.mp (by omega)
  induction j with
  | zero => simpa [tailMass] using (mass_bounds hp hne (fun h => k ≤ cherries h)).2
  | succ j ih =>
    have h : (k : ℝ) * tailMass p x (k+j+1) ≤ meanCherries p x * tailMass p x (k+j) := by
      apply le_trans _ (tail_upper hp hs hg hx (k+j))
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith : (k : ℝ) ≤ ↑(k+j) + 1)
        (mass_bounds hp hne _).1
    rw [pow_succ, pow_succ' (meanCherries p x), ← Nat.add_assoc, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ih (mean_nonneg hp hne)

theorem mean_of_tail (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hg : PairElimination p) (hx : 3 ≤ x.card) {k : ℕ} (hk : 0 < k)
    {d : ℝ} (h : d^(2*k) ≤ tailMass p x (2*k)) :
    k * d^2 ≤ meanCherries p x := by
  have hne : x.Nonempty := Finset.card_pos.mp (by omega)
  have b := tail_steps hp hs hg hx k k
  rw [← two_mul k] at b
  by_contra! hl
  have e := pow_lt_pow_left₀ hl (mean_nonneg hp hne) hk.ne'
  rw [mul_pow, ← pow_mul] at e
  exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left h (by positivity)) b)) e

end Bicomb
