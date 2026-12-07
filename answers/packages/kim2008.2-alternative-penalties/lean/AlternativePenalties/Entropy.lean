import AlternativePenalties.Defs

open scoped BigOperators

namespace AlternativePenalties

private theorem kl_expansion {n : ℕ} (p q : Vec n) (hp : ∀ j, 0 ≤ p j)
    (support : ∀ j, 0 < p j → 0 < q j) :
    kl p q = ∑ j, (p j * Real.log (p j) - p j * Real.log (q j)) := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases z : p j = 0
  · simp [z]
  · have pos := lt_of_le_of_ne (hp j) (Ne.symm z)
    rw [ite_eq_right z, Real.log_div z (support j pos).ne']
    ring

private theorem log_residual (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (support : 0 < x → 0 < y) :
    let g := x * Real.log x - x * Real.log y + (y - x)
    0 ≤ g ∧ (g = 0 ↔ x = y) := by
  by_cases zero : x = 0
  · subst x
    simp [hy, eq_comm]
  have xpos := lt_of_le_of_ne hx (Ne.symm zero)
  have ypos := support xpos
  have bound := Real.log_le_sub_one_of_pos (div_pos ypos xpos)
  have mult := mul_le_mul_of_nonneg_left bound hx
  have expand : x * (y/x - 1) = y - x := by field_simp
  rw [expand, Real.log_div ypos.ne' zero, mul_sub] at mult
  refine ⟨by linarith, ?_⟩
  constructor
  · intro eq
    by_contra diff
    have divne : y/x ≠ 1 := by
      intro one
      apply diff
      exact (by simpa using ((div_eq_iff zero).mp one) : y = x).symm
    have strict := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos ypos xpos) divne) xpos
    rw [expand, Real.log_div ypos.ne' zero, mul_sub] at strict
    linarith
  · rintro rfl
    ring

/-- KL is nonnegative and has only the diagonal as its finite zero set. -/
theorem supported_kl_nonnegative {n : ℕ} (p q : Vec n) (hp : simplex p) (hq : simplex q)
    (hs : ∀ j, 0 < p j → 0 < q j) : 0 ≤ kl p q ∧ (kl p q = 0 ↔ p = q) := by
  classical
  let g := fun j => p j * Real.log (p j) - p j * Real.log (q j) + (q j - p j)
  have hlocal (j : Fin n) : 0 ≤ g j ∧ (g j = 0 ↔ p j = q j) := log_residual _ _ (hp.1 j) (hq.1 j) (hs j)
  have sum_eq : (∑ j, g j) = kl p q := by
    rw [kl_expansion p q hp.1 hs]
    simp only [g, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, add_zero]
  refine ⟨sum_eq ▸ Finset.sum_nonneg fun j _ => (hlocal j).1, ?_⟩
  constructor
  · intro zero
    funext j
    apply (hlocal j).2.mp
    by_contra ne
    have pos := lt_of_le_of_ne (hlocal j).1 (Ne.symm ne)
    have overall := Finset.sum_pos' (fun i _ => (hlocal i).1) ⟨j, Finset.mem_univ j, pos⟩
    rw [sum_eq, zero] at overall
    exact (lt_irrefl _ overall)
  · intro eq
    rw [← sum_eq]
    exact Finset.sum_eq_zero fun j _ => (hlocal j).2.mpr (congrArg (fun v => v j) eq)

private theorem avg_simplex {n k : ℕ} (a : Vec n) (p : Fin n → Vec k)
    (ha : posSimplex a) (hp : ∀ i, simplex (p i)) : simplex (average a p) := by
  refine ⟨fun j => Finset.sum_nonneg (fun i _ => mul_nonneg (ha.1 i).le ((hp i).1 j)), ?_⟩
  unfold average
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (hp _).2, mul_one, ha.2]

private theorem avg_positive {n k : ℕ} (a : Vec n) (p : Fin n → Vec k)
    (ha : posSimplex a) (hp : ∀ i, simplex (p i)) (i : Fin n) (j : Fin k)
    (positive : 0 < p i j) : 0 < average a p j := by
  exact Finset.sum_pos' (fun t _ => mul_nonneg (ha.1 t).le ((hp t).1 j))
    ⟨i, Finset.mem_univ i, mul_pos (ha.1 i) positive⟩

/-- Raw Shannon entropy of shared rows varies even without across-site heterogeneity. -/
theorem homogeneous_raw_entropy_differs :
    entropy (![1, 0] : Vec 2) = 0 ∧
      entropy (![1/2, 1/2] : Vec 2) = Real.log 2 := by
  norm_num [entropy, Fin.sum_univ_two, Real.log_div]
  ring

/-- The finite part of the centered entropy identity allows all supported zero coordinates. -/
theorem entropy_center_identity {n k : ℕ} (a : Vec n) (p : Fin n → Vec k)
    (c : Vec k) (ha : posSimplex a) (hp : ∀ i, simplex (p i))
    (_hc : simplex c) (hs : ∀ j, 0 < average a p j → 0 < c j) :
    (∑ i, a i * kl (p i) c) = jensenShannon a p + kl (average a p) c := by
  have support (i : Fin n) (j : Fin k) (hi : 0 < p i j) : 0 < c j :=
    hs j (avg_positive a p ha hp i j hi)
  have cross : (∑ i, a i * ∑ j, p i j * Real.log (c j)) = ∑ j, average a p j * Real.log (c j) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  simp_rw [kl_expansion (average a p) c (avg_simplex a p ha hp).1 hs,
    kl_expansion _ c (fun j => (hp _).1 j) (support _), Finset.sum_sub_distrib, mul_sub]
  unfold jensenShannon entropy
  simp only [mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_sub_distrib, cross]
  ring

/-- The centered entropy penalty vanishes exactly for common site rows. -/
theorem centered_entropy_zero {n k : ℕ} (a : Vec n) (p : Fin n → Vec k)
    (ha : posSimplex a) (hp : ∀ i, simplex (p i)) :
    0 ≤ jensenShannon a p ∧ (jensenShannon a p = 0 ↔ ∀ i j, p i = p j) := by
  classical
  have local_bound (i : Fin n) := supported_kl_nonnegative (p i) (average a p) (hp i)
    (avg_simplex a p ha hp) (avg_positive a p ha hp i)
  have identity := entropy_center_identity a p (average a p) ha hp (avg_simplex a p ha hp) (fun _ h => h)
  have self : kl (average a p) (average a p) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hz : average a p j = 0 <;> simp [hz]
  rw [self, add_zero] at identity
  rw [← identity]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (ha.1 i).le (local_bound i).1), ?_⟩
  constructor
  · intro zero
    have each (i : Fin n) : p i = average a p := by
      apply (local_bound i).2.mp
      by_contra neq
      have pos := lt_of_le_of_ne (local_bound i).1 (Ne.symm neq)
      have positive := Finset.sum_pos' (fun j _ => mul_nonneg (ha.1 j).le (local_bound j).1)
        ⟨i, Finset.mem_univ i, mul_pos (ha.1 i) pos⟩
      rw [zero] at positive
      exact lt_irrefl _ positive
    exact fun i j => (each i).trans (each j).symm
  · intro same
    refine Finset.sum_eq_zero fun i _ => ?_
    have pmean : average a p = p i := by
      funext j
      unfold average
      simp_rw [same _ i, ← Finset.sum_mul, ha.2, one_mul]
    rw [(local_bound i).2.mpr pmean.symm, mul_zero]

theorem siteMix_positive {K : ℕ} (w l : Vec K) (hw : simplex w) (hl : ∀ k, 0 < l k) :
    0 < siteMix w l := by
  classical
  have existsPos : ∃ j, 0 < w j := by
    by_contra! all
    have zero : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (all j) (hw.1 j)
    rw [hw.2] at zero
    exact one_ne_zero zero
  obtain ⟨j, hj⟩ := existsPos
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw.1 i) (hl i).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (hl j)⟩

/-- The variational gap is the divergence to the posterior on a positive finite rate grid. -/
theorem marginal_entropy_gap {K : ℕ} (π l q : Vec K)
    (hπ : posSimplex π) (hl : ∀ k, 0 < l k) (hq : simplex q) :
    Real.log (siteMix π l) - ((∑ k, q k * Real.log (l k)) - kl q π) =
      kl q (ratePosterior π l) := by
  have mix := siteMix_positive π l ⟨fun k => (hπ.1 k).le, hπ.2⟩ hl
  have post (j : Fin K) : 0 < ratePosterior π l j := div_pos (mul_pos (hπ.1 j) (hl j)) mix
  simp_rw [kl_expansion q π hq.1 (fun j _ => hπ.1 j),
    kl_expansion q (ratePosterior π l) hq.1 (fun j _ => post j), ratePosterior,
    Real.log_div (mul_ne_zero (hπ.1 _).ne' (hl _).ne') mix.ne',
    Real.log_mul (hπ.1 _).ne' (hl _).ne', mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hq.2, one_mul]
  ring

/-- Exact two-leaf comparisons at the same rate histogram. -/
theorem hard_marginal_disagreement :
    let c₁ := jcPair (1/2) true
    let c₂ := jcPair (1/4) true
    let d₁ := jcPair (1/2) false
    let d₂ := jcPair (1/4) false
    c₁ * c₂ < ((c₁ + c₂) / 2)^2 ∧
      (c₁ + c₂) / 2 * ((d₁ + d₂) / 2) < c₁ * d₂ ∧
      c₂ * d₁ < c₁ * d₂ := by
  norm_num [jcPair]

end AlternativePenalties
