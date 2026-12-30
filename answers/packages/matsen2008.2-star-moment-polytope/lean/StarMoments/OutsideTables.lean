module

public import StarMoments.WitnessDefs
public import StarMoments.CFN
public import StarMoments.LowerBound

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n k m : ℕ}

theorem endpoint_parameter (S : Subsets n) : parameter (endpoint S) := by
  intro i
  unfold endpoint
  split <;> norm_num

theorem empty_value (z : Site n) :
    starTable (endpoint ∅) z = 1 / 2^n := by
  rw [← reconstruct (starTable (endpoint ∅)) z,endpoint_transform]
  have he (A : Subsets n) : endpointProfile ∅ A = if A = ∅ then 1 else 0 := by
    by_cases h : A = ∅ <;> simp [endpointProfile,h]
  simp [he]

theorem pair_value (x y : Fin n) (hne : x ≠ y) (z : Site n) :
    starTable (endpoint {x,y}) z =
      (1 + realSign (z x) * realSign (z y)) / 2^n := by
  have hs : ({x,y} : Subsets n).card = 2 := by simp [hne]
  have he (A : Subsets n) : endpointProfile {x,y} A =
      (if A = ∅ then 1 else 0) + if A = {x,y} then 1 else 0 := by
    by_cases h : A = ∅
    · simp [h,endpointProfile]
    by_cases ha : A = {x,y}
    · simp [ha,endpointProfile,hne]
    have hn : ¬ (Even A.card ∧ A ⊆ {x,y}) := by
      rintro ⟨⟨t,ht⟩,hb⟩
      have hc := Finset.card_le_card hb
      have hp := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
      exact ha (Finset.eq_of_subset_of_card_le hb (by omega))
    rw [endpointProfile,ite_eq_right h,ite_eq_right ha,zero_add]
    split_ifs <;> tauto
  rw [← reconstruct (starTable (endpoint {x,y})) z,endpoint_transform]
  simp [he,add_mul,Finset.sum_add_distrib,character_as_product,hne]

theorem outside_fourier (f : Locations k m ↪ Fin n) (a : Choices k m) :
    fourier (outsideTable f a) = outsidePoint f a := by
  funext A
  have hsum : fourier (fun z => ∑ e, starTable (endpoint (edges f a e)) z) A =
      ∑ e, endpointProfile (edges f a e) A := by
    rw [fourier_sum (fun e => starTable (endpoint (edges f a e)))]
    simp [endpoint_transform]
  unfold outsideTable
  rw [fourier_div,outsidePoint,← hsum,← endpoint_transform]
  simp only [fourier,sub_mul,Finset.sum_sub_distrib]

theorem outside_total (f : Locations k m ↪ Fin n) (a : Choices k m) (hk : 0 < k)
    (hm : 0 < m) : (∑ z, outsideTable f a z) = 1 := by
  have he : fourier (outsideTable f a) ∅ = 1 := by
    rw [outside_fourier]
    exact (outside_normalized f a hk hm).1
  simpa [fourier] using he

theorem no_match {f : Locations k m ↪ Fin n} {a : Choices k m}
    (hk : 0 < k) (hm : 0 < m) (z : Site n) (hz : ¬ 0 < outsideTable f a z)
    {x y : Fin n} (hne : x ≠ y) (e : Index k m) (he : edges f a e = {x,y}) :
    z x ≠ z y := by
  intro heq
  have h := Finset.single_le_sum (f := fun g => starTable (endpoint (edges f a g)) z)
    (fun g _ => (site_law (endpoint_parameter _)).1 z) (Finset.mem_univ e)
  rw [he,pair_value _ _ hne,heq,realSign_sq] at h
  apply hz
  unfold outsideTable
  apply div_pos _ (total_pos hk hm)
  rw [empty_value]
  exact sub_pos.mpr ((div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 1+1)
    (by positivity : (0:ℝ) < 2^n)).trans_le h)

/-- `thm:positive` A failure of positivity determines an exclusive-or code. -/
theorem bad_pattern {f : Locations (k+1) m ↪ Fin n} {a : Choices (k+1) m}
    (hm : 0 < m) (hz : ¬ ∀ z, 0 < outsideTable f a z) :
    ∃ u : Fin k → Bool, ∃ v : Fin m → Bool, a = signedPattern u v := by
  obtain ⟨z,hz⟩ := not_forall.mp hz
  let x (i : Fin (k+1)) := z (f (.inl (i,true)))
  let y (j : Fin m) := z (f (.inr j))
  have ha (i j) : a i j = xor (x i) (y j) := by
    have h1 : z (f (.inl (i,false))) ≠ z (f (.inl (i,true))) :=
      no_match (by omega) hm z hz (by simp) (.inl i) rfl
    have h2 : z (f (.inl (i,a i j))) ≠ z (f (.inr j)) :=
      no_match (by omega) hm z hz (by simp) (.inr (i,j)) rfl
    unfold x y
    cases h : a i j <;> rw [h] at h2 <;>
      cases e₀ : z (f (.inl (i,false))) <;> cases e₁ : z (f (.inl (i,true))) <;>
      cases e₂ : z (f (.inr j)) <;> simp_all
  refine ⟨fun i => xor (x i.succ) (x 0),fun j => xor (x 0) (y j),?_⟩
  funext i j
  rw [ha]
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [signedPattern,Fin.cases_succ]
    cases x i.succ <;> cases x 0 <;> cases y j <;> rfl

end StarMoments
