module

public import LinkedConcordance.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


lemma signParity (b : Bool) (d : ℕ) :
    sign b ^ d = if d % 2 = 1 then sign b else 1 := by
  have h : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
  conv_lhs => rw [← Nat.mod_add_div d 2, pow_add, pow_mul, h, one_pow, mul_one]
  rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]

lemma signOverlap {n : ℕ} (b : Bool) (s t : Finset (Fin n)) :
    (∏ i ∈ s, if i ∈ t then sign b else 1) =
      if (t ∩ s).card % 2 = 1 then sign b else 1 := by
  rw [Finset.prod_ite_mem s t (fun _ => sign b), Finset.prod_const, Finset.inter_comm,
    signParity]

/-- `lem:characters` Only branches with odd selected progeny contribute sign factors. -/
theorem parity_on_branches {n k b : ℕ}
    (descendants : Fin k → Fin b → Finset (Samples n))
    (a : Mask n k) (root : Fin k → Sign) (edge : Fin k → Fin b → Sign)
    (y : Pattern n k)
    (hy : ∀ j i, sign (y j i) =
      sign (root j) * ∏ e : Fin b, if i ∈ descendants j e then sign (edge j e) else 1) :
    character a y =
      (∏ j, sign (root j) ^ (a j).card) *
        ∏ j, ∏ e : Fin b,
          if (descendants j e ∩ a j).card % 2 = 1 then sign (edge j e) else 1 := by
  simp only [character, hy, Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun e _ => signOverlap _ _ _

lemma signCharacter {n k : ℕ} (a : Mask n k) (y : Pattern n k) :
    |character a y| = 1 := by
  have h (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  simp [character, Finset.abs_prod, h]

/-- `thm:likelihood` Characters separate labelled patterns. -/
theorem walsh_orthogonal {n k : ℕ} (y z : Pattern n k) :
    ∑ a : Mask n k, character a y * character a z =
      if y = z then (2 : ℝ) ^ (n * k) else 0 := by
  classical
  let φ := fun j i => sign (y j i) * sign (z j i)
  have c (j : Fin k) : ∑ s : Finset (Fin n), ∏ i ∈ s, φ j i =
      ∏ i : Fin n, (1 + φ j i) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  unfold character
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (s : Finset (Fin n)) => ∏ i ∈ s, φ j i)]
  simp only [c]
  split
  · subst z
    have h (j i) : 1 + φ j i = 2 := by
      unfold φ
      cases y j i <;> norm_num [sign]
    simp [h, pow_mul]
  · rename_i hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
    refine Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    dsimp [φ]
    cases hy : y j i <;> cases hz : z j i <;> simp_all [sign]

/-- `thm:likelihood` Even coefficients invert any marked array whose odd coefficients vanish. -/
theorem marked_fourier_inversion {n k : ℕ} {H : Type*}
    (joint : Pattern n k → H → ℝ)
    (odd_vanishes : ∀ a h, ¬ evenMask a → coefficient joint a h = 0)
    (y : Pattern n k) (h : H) :
    inversion (coefficient joint) y h = joint y h := by
  classical
  have same (a : Mask n k) :
      (if evenMask a then character a y * coefficient joint a h else 0) =
        ∑ z, character a y * character a z * joint z h := by
    have drop : (if evenMask a then character a y * coefficient joint a h else 0) =
        character a y * coefficient joint a h := by
      split
      · rfl
      · rename_i ha
        rw [odd_vanishes a h ha, mul_zero]
    rw [drop, coefficient, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  unfold inversion
  simp only [same]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, walsh_orthogonal, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact inv_mul_cancel_left₀ (by positivity) _

/-- `thm:likelihood` Inversion preserves posterior weights at positive evidence. -/
theorem posterior_inversion {n k : ℕ} {S H : Type*} [Fintype S] [Fintype H]
    (joint : S → Pattern n k → H → ℝ) (prior : S → ℝ)
    (odd_vanishes : ∀ s a h, ¬ evenMask a → coefficient (joint s) a h = 0)
    (y : Pattern n k) (s : S) (h : H)
    (positiveEvidence : 0 < ∑ s', ∑ h', prior s' * joint s' y h') :
    posteriorWeight prior (fun s' => inversion (coefficient (joint s')) y) s h =
      posteriorWeight prior (fun s' => joint s' y) s h := by
  have e : (fun s' => inversion (coefficient (joint s')) y) = (fun s' => joint s' y) :=
    funext fun s' => funext fun h' => marked_fourier_inversion _ (odd_vanishes s') y h'
  unfold posteriorWeight
  rw [e, div_eq_div_iff positiveEvidence.ne' positiveEvidence.ne']

/-- `thm:likelihood` Bayesian weights sum to one at positive evidence. -/
theorem posterior_mass {S H : Type*} [Fintype S] [Fintype H]
    (joint : S → H → ℝ) (prior : S → ℝ)
    (positiveEvidence : 0 < ∑ s, ∑ h, prior s * joint s h) :
    ∑ s, ∑ h, posteriorWeight prior joint s h = 1 := by
  unfold posteriorWeight
  simp only [← Finset.sum_div]
  exact div_self positiveEvidence.ne'

end LinkedConcordance
