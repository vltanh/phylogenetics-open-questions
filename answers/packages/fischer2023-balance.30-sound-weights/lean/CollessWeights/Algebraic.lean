module

public import CollessWeights.Tower
public import CollessWeights.Trees

@[expose] public section
namespace CollessWeights
open Polynomial
open scoped BigOperators

theorem prime_binomial_irreducible (p n : ℕ) (hp : Nat.Prime p) (hn : 0 < n) :
    Irreducible ((X : ℚ[X])^n - C (p:ℚ)) := by
  let g : ℤ[X] := X^n - C (p:ℤ)
  have hm : g.Monic := monic_X_pow_sub_C _ hn.ne'
  have hpz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime hpz.ne_zero).2 hpz
  have hg : Irreducible g := by
    apply irreducible_of_eisenstein_criterion hP
    · rw [hm.leadingCoeff]
      exact fun he => hpz.not_dvd_one (Ideal.mem_span_singleton.mp he)
    · intro k hk
      change (k : WithBot ℕ) < (X^n - C (p:ℤ)).degree at hk
      rw [degree_X_pow_sub_C hn] at hk
      have hkn : k < n := WithBot.coe_lt_coe.mp hk
      change (X^n - C (p:ℤ)).coeff k ∈ P
      rw [coeff_sub, coeff_X_pow, coeff_C, if_neg hkn.ne]
      by_cases he : k = 0
      · simp only [he, if_true, zero_sub]
        exact P.neg_mem (Ideal.mem_span_singleton_self _)
      · simp [he]
    · apply natDegree_pos_iff_degree_pos.1
      change 0 < (X^n - C (p:ℤ)).natDegree
      rwa [natDegree_X_pow_sub_C]
    · change (X^n - C (p:ℤ)).coeff 0 ∉ (Ideal.span {(p:ℤ)})^2
      rw [coeff_sub, coeff_X_pow, coeff_C, if_neg (Nat.ne_of_lt hn), if_pos rfl, zero_sub,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg, ← Nat.cast_pow,
        Int.natCast_dvd_natCast]
      intro hd
      have hb := Nat.le_of_dvd hp.pos hd
      have ht := Nat.mul_lt_mul_of_pos_right hp.one_lt hp.pos
      simp only [Nat.one_mul, ← pow_two] at ht
      omega
    · exact hm.isPrimitive
  have hi := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hg
  simpa [g] using hi

theorem tower_rebase (p m M d : ℕ) (hm : 2 ≤ m) (hd : d ≤ M) :
    (tower p m M)^(m^(M-d)) = tower p m d := by
  have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold tower
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_pow]
  congr 1
  have he : (m:ℝ)^M = (m:ℝ)^(M-d) * (m:ℝ)^d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [he]
  field_simp [hmp.ne']

theorem profile_size_with_leaves (f : ℕ → ℝ) (w : List ℕ) (hw : allowed w) :
    fsize f (regular w) = (w.prod:ℝ)*f 0 +
      ∑ d ∈ w.toFinset, (profile d w : ℝ) * f d := by
  rw [adjusted_size f w hw]
  unfold profileSize adjusted
  simp_rw [mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, degree_conservation]
  ring

noncomputable def towerPolynomial (p m M : ℕ) (w : List ℕ) : ℚ[X] :=
  C ((w.prod:ℚ) * (p:ℚ)) +
    ∑ k ∈ w.toFinset, monomial (m^(M-k)) (profile k w : ℚ)

theorem tower_polynomial_size (p m M : ℕ) (hm : 2 ≤ m) (w : List ℕ) (hw : allowed w)
    (hM : ∀ k ∈ w, k ≤ M) :
    aeval (tower p m M) (towerPolynomial p m M w) = fsize (tower p m) (regular w) := by
  rw [profile_size_with_leaves _ _ hw]
  have t0 : tower p m 0 = p := by simp [tower]
  simp only [towerPolynomial, map_add, map_sum, aeval_C, aeval_monomial,
    map_mul, map_natCast, t0]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [tower_rebase p m M d hm (hM d (List.mem_toFinset.mp hd))]

theorem tower_polynomial_degree (p m M : ℕ) (hm : 2 ≤ m) (w : List ℕ) (hw : allowed w)
    (hM : ∀ k ∈ w, k ≤ M) : (towerPolynomial p m M w).natDegree ≤ m^M-1 := by
  apply natDegree_le_iff_coeff_eq_zero.2
  intro n hn
  have hp : 0 < m^M := Nat.pow_pos (by omega)
  have hz : n ≠ 0 := by omega
  rw [← lcoeff_apply n]
  simp only [towerPolynomial, map_add, map_sum, lcoeff_apply, coeff_C,
    if_neg hz, zero_add]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := List.mem_toFinset.mp hk
  have hlt : m^(M-k) < m^M := Nat.pow_lt_pow_right (by omega)
    (by have := hw k hk'; have := hM k hk'; omega)
  simp only [coeff_monomial, Finsupp.single_apply, if_neg (show m^(M-k) ≠ n by omega)]

theorem tower_polynomial_profile (p m M : ℕ) (hm : 2 ≤ m) (w : List ℕ)
    (hM : ∀ k ∈ w, k ≤ M) (k : ℕ) (hk : k ≤ M) :
    (towerPolynomial p m M w).coeff (m^(M-k)) = (profile k w : ℚ) := by
  have hp : m^(M-k) ≠ 0 := (Nat.pow_pos (by omega)).ne'
  rw [← lcoeff_apply (m^(M-k))]
  simp only [towerPolynomial, map_add, map_sum,
    lcoeff_apply, coeff_C, if_neg hp, zero_add]
  calc
    _ = ∑ d ∈ w.toFinset, if d = k then (profile k w : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases he : d = k
      · simp [he]
      · have hdM := hM d (List.mem_toFinset.mp hd)
        have hn : m^(M-d) ≠ m^(M-k) := by
          intro H
          have h := (Nat.pow_right_injective hm) H
          apply he
          omega
        simp [coeff_monomial, Finsupp.single_apply, he, hn]
    _ = _ := by
      by_cases h : k ∈ w
      · simp [List.mem_toFinset.mpr h]
      · simp [List.mem_toFinset.not.mpr h, profile_zero_of_not_mem k w h]

theorem tower_sound (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity) (hD : Faithful D) : Sound D (tower p m) := by
  have hnon k : 0 ≤ tower p m k := le_trans (by norm_num) (tower_bounds p m k hp hm).1.le
  apply (hyperplane_criterion D hD _ hnon).2
  intro u v hu hv hne hsize
  let M := u.sum+v.sum
  let N := m^M
  let x := tower p m M
  have hNu : ∀ k ∈ u, k ≤ M := fun k hk => (List.le_sum_of_mem hk).trans (by dsimp [M]; omega)
  have hNv : ∀ k ∈ v, k ≤ M := fun k hk => (List.le_sum_of_mem hk).trans (by dsimp [M]; omega)
  have hN : 0 < N := Nat.pow_pos (by omega)
  let g : ℚ[X] := X^N - C (p:ℚ)
  let f := towerPolynomial p m M u - towerPolynomial p m M v
  have hg : g = minpoly ℚ x := by
    apply minpoly.eq_of_irreducible_of_monic (prime_binomial_irreducible p N hp hN)
      _ (monic_X_pow_sub_C _ hN.ne')
    simp [g, x, N, tower_power p m M hp hm]
  have hf : aeval x f = 0 := by
    simp only [f, map_sub, x, tower_polynomial_size p m M hm u hu hNu,
      tower_polynomial_size p m M hm v hv hNv]
    rw [adjusted_size _ _ hu, adjusted_size _ _ hv, hsize, sub_self]
  have hdegree : f.natDegree ≤ N-1 :=
    (natDegree_sub_le _ _).trans (max_le (tower_polynomial_degree p m M hm u hu hNu)
      (tower_polynomial_degree p m M hm v hv hNv))
  have hzero : f = 0 := by
    by_contra hn
    have hle := natDegree_le_of_dvd (minpoly.dvd ℚ x hf) hn
    rw [← hg] at hle
    have hd : g.natDegree = N := natDegree_X_pow_sub_C _
    omega
  have heq : towerPolynomial p m M u = towerPolynomial p m M v := sub_eq_zero.mp hzero
  apply hne
  apply recover_profile _ _ hu hv
  intro k _
  by_cases hk : k ≤ M
  · have h := congrArg (fun g : ℚ[X] => g.coeff (m^(M-k))) heq
    simp only [tower_polynomial_profile p m M hm u hNu k hk,
      tower_polynomial_profile p m M hm v hNv k hk] at h
    exact_mod_cast h
  · rw [profile_zero_of_not_mem k u (fun h => hk (hNu _ h)),
      profile_zero_of_not_mem k v (fun h => hk (hNv _ h))]

end CollessWeights
