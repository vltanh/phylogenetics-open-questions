import TriplePrediction.Certificates
import TriplePrediction.Profiles

namespace TriplePrediction

theorem good_optimum (t : ℕ) (ht : 0<t) :
    Optimum 4 t .triple goodWords (full 4 t) (7*(t:ℤ)) := by
  refine ⟨?_,?_⟩
  · have h := stretch_witness 4 t .triple goodWords zero goodWitness ht
      good_witness_checked.1
    rw [good_witness_checked.2.1,good_witness_checked.2.2] at h
    simpa [HasCost,scale,zero,full,Nat.mul_comm,mul_comm] using h
  · intro d hd
    have h := certificate_sound 4 t .triple goodWords goodPotential
      (by omega) ht good_certified hd
    rw [potential_full 4 t goodPotential ht,potential_zero,
      good_endpoints.1,good_endpoints.2] at h
    simpa [mul_comm] using h

theorem bad_optimum (t : ℕ) (ht : 0<t) :
    Optimum 4 t .triple badWords (full 4 t) (8*(t:ℤ)) := by
  refine ⟨?_,?_⟩
  · have h := stretch_witness 4 t .triple badWords zero badWitness ht
      bad_witness_checked.1
    rw [bad_witness_checked.2.1,bad_witness_checked.2.2] at h
    simpa [HasCost,scale,zero,full,Nat.mul_comm,mul_comm] using h
  · intro d hd
    have h := certificate_sound 4 t .triple badWords badPotential
      (by omega) ht bad_certified hd
    rw [potential_full 4 t badPotential ht,potential_zero,
      bad_endpoints.1,bad_endpoints.2] at h
    simpa [mul_comm] using h

theorem xy_optimum (t : ℕ) (ht : 0<t) :
    Optimum 4 t .pair xyWords (pairEnd 4 t) (3*(t:ℤ)) := by
  refine ⟨?_,?_⟩
  · have h := stretch_witness 4 t .pair xyWords zero xyWitness ht
      xy_witness_checked.1
    rw [xy_witness_checked.2.1,xy_witness_checked.2.2] at h
    simpa [HasCost,scale,zero,pairEnd,Nat.mul_comm,mul_comm] using h
  · intro d hd
    have h := certificate_sound 4 t .pair xyWords xyPotential
      (by omega) ht xy_certified hd
    rw [potential_pairEnd 4 t xyPotential ht,potential_zero,
      xy_endpoints.1,xy_endpoints.2] at h
    simpa [mul_comm] using h

theorem xg_optimum (t : ℕ) (ht : 0<t) :
    Optimum 4 t .pair xgWords (pairEnd 4 t) (2*(t:ℤ)) := by
  refine ⟨?_,?_⟩
  · have h := stretch_witness 4 t .pair xgWords zero xgWitness ht
      xg_witness_checked.1
    rw [xg_witness_checked.2.1,xg_witness_checked.2.2] at h
    simpa [HasCost,scale,zero,pairEnd,Nat.mul_comm,mul_comm] using h
  · intro d hd
    have h := certificate_sound 4 t .pair xgWords xgPotential
      (by omega) ht xg_certified hd
    rw [potential_pairEnd 4 t xgPotential ht,potential_zero,
      xg_endpoints.1,xg_endpoints.2] at h
    simpa [mul_comm] using h

theorem xb_optimum (t : ℕ) (ht : 0<t) :
    Optimum 4 t .pair xbWords (pairEnd 4 t) (2*(t:ℤ)) := by
  refine ⟨?_,?_⟩
  · have h := stretch_witness 4 t .pair xbWords zero xbWitness ht
      xb_witness_checked.1
    rw [xb_witness_checked.2.1,xb_witness_checked.2.2] at h
    simpa [HasCost,scale,zero,pairEnd,Nat.mul_comm,mul_comm] using h
  · intro d hd
    have h := certificate_sound 4 t .pair xbWords xbPotential
      (by omega) ht xb_certified hd
    rw [potential_pairEnd 4 t xbPotential ht,potential_zero,
      xb_endpoints.1,xb_endpoints.2] at h
    simpa [mul_comm] using h

theorem yg_optimum (t : ℕ) (ht : 0<t) :
    Optimum 4 t .pair ygWords (pairEnd 4 t) (2*(t:ℤ)) := by
  refine ⟨?_,?_⟩
  · have h := stretch_witness 4 t .pair ygWords zero ygWitness ht
      yg_witness_checked.1
    rw [yg_witness_checked.2.1,yg_witness_checked.2.2] at h
    simpa [HasCost,scale,zero,pairEnd,Nat.mul_comm,mul_comm] using h
  · intro d hd
    have h := certificate_sound 4 t .pair ygWords ygPotential
      (by omega) ht yg_certified hd
    rw [potential_pairEnd 4 t ygPotential ht,potential_zero,
      yg_endpoints.1,yg_endpoints.2] at h
    simpa [mul_comm] using h

theorem yb_optimum (t : ℕ) (ht : 0<t) :
    Optimum 4 t .pair ybWords (pairEnd 4 t) (2*(t:ℤ)) := by
  refine ⟨?_,?_⟩
  · have h := stretch_witness 4 t .pair ybWords zero ybWitness ht
      yb_witness_checked.1
    rw [yb_witness_checked.2.1,yb_witness_checked.2.2] at h
    simpa [HasCost,scale,zero,pairEnd,Nat.mul_comm,mul_comm] using h
  · intro d hd
    have h := certificate_sound 4 t .pair ybWords ybPotential
      (by omega) ht yb_certified hd
    rw [potential_pairEnd 4 t ybPotential ht,potential_zero,
      yb_endpoints.1,yb_endpoints.2] at h
    simpa [mul_comm] using h

/-- The two length-4t binary triples have the same ordered pairwise distance data. -/
theorem uniform_pair_distances (t : ℕ) (ht : 0<t) :
    Optimum 4 t .pair xyWords (pairEnd 4 t) (3*(t:ℤ)) ∧
    Optimum 4 t .pair xgWords (pairEnd 4 t) (2*(t:ℤ)) ∧
    Optimum 4 t .pair xbWords (pairEnd 4 t) (2*(t:ℤ)) ∧
    Optimum 4 t .pair ygWords (pairEnd 4 t) (2*(t:ℤ)) ∧
    Optimum 4 t .pair ybWords (pairEnd 4 t) (2*(t:ℤ)) := by
  exact ⟨xy_optimum t ht,xg_optimum t ht,xb_optimum t ht,
    yg_optimum t ht,yb_optimum t ht⟩

/-- The triple excess is zero in the first world and t in the second. -/
theorem uniform_triple_costs (t : ℕ) (ht : 0<t) :
    Optimum 4 t .triple goodWords (full 4 t) (7*(t:ℤ)) ∧
    Optimum 4 t .triple badWords (full 4 t) (8*(t:ℤ)) := by
  exact ⟨good_optimum t ht,bad_optimum t ht⟩

/-- At t=1 even the complete optimal edit-count multisets coincide, including ties. -/
theorem optimal_edit_count_profiles :
    minHistoryCost X Y = 3 ∧ minHistoryCost X G = 2 ∧
    minHistoryCost X B = 2 ∧ minHistoryCost Y G = 2 ∧ minHistoryCost Y B = 2 ∧
    optimalSummaries X Y =
      (⟨3,0,0⟩ ::ₘ Multiset.replicate 5 ⟨1,1,1⟩) ∧
    optimalSummaries X G = {⟨2,0,0⟩} ∧
    optimalSummaries X B = {⟨2,0,0⟩} ∧
    optimalSummaries Y G = {⟨0,1,1⟩} ∧
    optimalSummaries Y B = {⟨0,1,1⟩} := by
  decide +kernel

/-- Any common numerical prediction has error at least t/2 in one world. -/
theorem additive_prediction_bound (t : ℕ) (q : ℝ) :
    (t:ℝ)/2 ≤ max (abs (q-7*(t:ℝ))) (abs (q-8*(t:ℝ))) := by
  have h := abs_sub_le (7*(t:ℝ)) q (8*(t:ℝ))
  have h0 : abs (7*(t:ℝ)-8*(t:ℝ)) = (t:ℝ) := by
    have he : 7*(t:ℝ)-8*(t:ℝ) = -(t:ℝ) := by ring
    rw [he,abs_neg,abs_of_nonneg (Nat.cast_nonneg t)]
  rw [h0,abs_sub_comm (7*(t:ℝ)) q] at h
  have h1 := le_max_left (abs (q-7*(t:ℝ))) (abs (q-8*(t:ℝ)))
  have h2 := le_max_right (abs (q-7*(t:ℝ))) (abs (q-8*(t:ℝ)))
  linarith

/-- An interval sound for both indistinguishable worlds must have width at least t. -/
theorem interval_width (t : ℕ) (lo hi : ℝ) (hl : lo≤7*(t:ℝ))
    (hh : 8*(t:ℝ)≤hi) : (t:ℝ)≤hi-lo := by
  linarith

/-- No classifier of only the three distances can be correct on both triples. -/
theorem no_distance_classifier (t : ℕ) (f : ℕ×ℕ×ℕ → Bool) :
    ¬(f (3*t,2*t,2*t)=false ∧ f (3*t,2*t,2*t)=true) := by
  simp

end TriplePrediction
