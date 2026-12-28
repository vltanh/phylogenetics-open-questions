import DivergingKmers.Edges

/-! The all-size combinatorial covariance bound. The product-law interpretation
is supplied by PairLaw and Realization, rather than postulated here. -/
noncomputable section
open scoped BigOperators symmDiff
namespace DivergingKmers

theorem fiberMoment_card (ρ : ℝ) (L i r p s : ℕ) :
    fiberMoment ρ L i r p s =
      (fiber L i r p s).card * ρ^(edge i r ∆ edge p s).card := by
  classical
  unfold fiberMoment fourthMoment moment
  calc
    _ = (∑ j ∈ Finset.range L, ∑ u ∈ Finset.range L,
        if edgeMatch i r p s j u then (1:ℝ) else 0) *
        ρ^(edge i r ∆ edge p s).card := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro u _
      unfold edgeMatch
      split_ifs <;> simp
    _ = _ := by
      rw [← Finset.sum_product']
      simp only [Finset.sum_boole, fiber]
      rfl

theorem fiber_same_diagonal (ρ : ℝ) (L i r : ℕ) (hr : 0 < r) :
    fiberMoment ρ L i r i r = L := by
  have hmatch (j u : ℕ) : edgeMatch i r i r j u ↔ j = u := by
    rw [edge_match_same r i i j u hr]
    omega
  change (∑ j ∈ Finset.range L, ∑ u ∈ Finset.range L,
    if edgeMatch i r i r j u then ρ^(edge i r ∆ edge i r).card else 0) = L
  have hfilter : (Finset.range L).filter (fun x => x < L) = Finset.range L :=
    Finset.filter_true_of_mem (fun _ hx => Finset.mem_range.mp hx)
  simp [hmatch, hfilter]

theorem fiber_same_offdiagonal_card (L i p r : ℕ) (hr : 0 < r) (hip : i ≠ p) :
    (fiber L i r p r).card ≤ 2 := by
  have hsub : fiber L i r p r ⊆ {(i,p),(p,i)} := by
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    rw [edge_match_same r i p z.1 z.2 hr] at h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h with ⟨h, _⟩ | ⟨hj, hu⟩ | ⟨hj, hu⟩
    · exact (hip h).elim
    · exact Or.inl (Prod.ext hj.symm hu.symm)
    · exact Or.inr (Prod.ext hu.symm hj.symm)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem fiber_same_offdiagonal_le (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L i p r : ℕ) (hr : 0 < r) (hip : i ≠ p) :
    fiberMoment ρ L i r p r ≤ 2 := by
  rw [fiberMoment_card]
  have hc : ((fiber L i r p r).card : ℝ) ≤ 2 :=
    Nat.cast_le.mpr (fiber_same_offdiagonal_card L i p r hr hip)
  have hp : ρ^(edge i r ∆ edge p r).card ≤ 1 := pow_le_one₀ hρ0 hρ1
  calc
    _ ≤ (fiber L i r p r).card * (1:ℝ) :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ ≤ 2 := by simpa using hc

theorem covariance_diagonal_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L r : ℕ) (hr : 0 < r) : covariancePolynomial ρ L r r ≤ 3*(L:ℝ)^2 := by
  have hterm (i p : ℕ) : fiberMoment ρ L i r p r - ρ^4 ≤
      (if p=i then (L:ℝ) else 0) + 2 := by
    by_cases h : i=p
    · subst p
      rw [fiber_same_diagonal ρ L i r hr]
      simp only [if_true]
      nlinarith [pow_nonneg hρ0 4]
    · have hf := fiber_same_offdiagonal_le ρ hρ0 hρ1 L i p r hr h
      simp only [if_neg (Ne.symm h)]
      nlinarith [pow_nonneg hρ0 4]
  unfold covariancePolynomial
  calc
    _ ≤ ∑ i ∈ Finset.range L, ∑ p ∈ Finset.range L,
        ((if p=i then (L:ℝ) else 0)+2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => hterm i p
    _ = 3*(L:ℝ)^2 := by
      have hrow (i : ℕ) (hi : i ∈ Finset.range L) :
          (∑ p ∈ Finset.range L, ((if p=i then (L:ℝ) else 0)+2)) =
            (L:ℝ)+2*L := by
        simp [Finset.sum_add_distrib, hi]
        ring
      rw [Finset.sum_congr rfl hrow]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem fiber_disjoint_exact (ρ : ℝ) (L r s i p : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (hi : i ∈ Finset.range L) (hp : p ∈ Finset.range L)
    (ht : ¬ touches i r p s) : fiberMoment ρ L i r p s = ρ^4 := by
  have hmatch := disjoint_match_unique r s i p
  change (∑ j ∈ Finset.range L, ∑ u ∈ Finset.range L,
    if edgeMatch i r p s j u then ρ^(edge i r ∆ edge p s).card else 0) = ρ^4
  simp_rw [hmatch _ _ hr hs hrs ht, symmDiff_card_disjoint r s i p hr hs ht]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro u _ hu
      simp [Ne.symm hu]
    · intro h
      exact (h hp).elim
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro u _
    simp [Ne.symm hj]
  · intro h
    exact (h hi).elim

theorem fiber_touch_contribution_le (ρ : ℝ) (L r s i p : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (ht : touches i r p s) :
    fiberMoment ρ L i r p s - ρ^4 ≤ 1 := by
  rw [fiberMoment_card, symmDiff_card_touch r s i p hr hs hrs ht]
  have hc : ((fiber L i r p s).card : ℝ) ≤ 2 :=
    Nat.cast_le.mpr (fiber_card_le_two L r s i p hr hs hrs)
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg ρ)
  nlinarith [sq_nonneg (ρ^2-1)]

theorem covariance_distinct_bound (ρ : ℝ) (L r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    covariancePolynomial ρ L r s ≤ 4*(L:ℝ) := by
  classical
  have hterm (i : ℕ) (hi : i ∈ Finset.range L) (p : ℕ) (hp : p ∈ Finset.range L) :
      fiberMoment ρ L i r p s - ρ^4 ≤ if touches i r p s then 1 else 0 := by
    by_cases ht : touches i r p s
    · simpa [ht] using fiber_touch_contribution_le ρ L r s i p hr hs hrs ht
    · simp [ht, fiber_disjoint_exact ρ L r s i p hr hs hrs hi hp ht]
  have hrow (i : ℕ) :
      (∑ p ∈ Finset.range L, if touches i r p s then (1:ℝ) else 0) ≤ 4 := by
    rw [Finset.sum_boole]
    exact Nat.cast_le.mpr (touch_count_le_four L i r s)
  unfold covariancePolynomial
  calc
    _ ≤ ∑ i ∈ Finset.range L, ∑ p ∈ Finset.range L,
        if touches i r p s then (1:ℝ) else 0 :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun p hp => hterm i hi p hp
    _ ≤ ∑ _i ∈ Finset.range L, (4:ℝ) := Finset.sum_le_sum fun i _ => hrow i
    _ = 4*(L:ℝ) := by simp; ring

theorem averaged_variance_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    averagedVariancePolynomial ρ L R ≤ 3/(R:ℝ)+4/(L:ℝ) := by
  have hterm (r s : ℕ) : covariancePolynomial ρ L (r+1) (s+1) ≤
      (if s=r then 3*(L:ℝ)^2 else 0)+4*(L:ℝ) := by
    by_cases h : r=s
    · subst s
      simp only [if_true]
      have hd := covariance_diagonal_bound ρ hρ0 hρ1 L (r+1) (by omega)
      linarith [Nat.cast_nonneg (α := ℝ) L]
    · simp only [if_neg (Ne.symm h), zero_add]
      exact covariance_distinct_bound ρ L (r+1) (s+1) (by omega) (by omega) (by omega)
  have htotal : (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
      covariancePolynomial ρ L (r+1) (s+1)) ≤
      (R:ℝ)*(3*(L:ℝ)^2+4*(L:ℝ)*R) := by
    calc
      _ ≤ ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
          ((if s=r then 3*(L:ℝ)^2 else 0)+4*(L:ℝ)) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hterm r s
      _ = _ := by
        have hrow (r : ℕ) (hr : r ∈ Finset.range R) :
            (∑ s ∈ Finset.range R,
              ((if s=r then 3*(L:ℝ)^2 else 0)+4*(L:ℝ))) =
              3*(L:ℝ)^2+4*(L:ℝ)*R := by
          simp [Finset.sum_add_distrib,hr]; ring
        rw [Finset.sum_congr rfl hrow]
        simp
        ring
  have hL' : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  unfold averagedVariancePolynomial
  apply (div_le_iff₀ (sq_pos_of_pos (mul_pos hR' hL'))).2
  have heq : (3/(R:ℝ)+4/(L:ℝ))*((R:ℝ)*L)^2 =
      (R:ℝ)*(3*(L:ℝ)^2+4*(L:ℝ)*R) := by
    field_simp [ne_of_gt hL', ne_of_gt hR']
    <;> ring
  rw [heq]
  exact htotal

end DivergingKmers
