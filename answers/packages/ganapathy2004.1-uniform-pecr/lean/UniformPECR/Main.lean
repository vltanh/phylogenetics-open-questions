import UniformPECR.Defs

set_option autoImplicit false

open UniformPECR
open scoped BigOperators

namespace UniformPECRChallenge

private lemma refinement_positive (r : ℕ) : 0 < refinementCount r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [refinementCount]
    exact Nat.mul_pos (by omega) ih

/-- A merged component count majorizes both separate counts multiplied together. -/
theorem refinement_envelope (k l : ℕ) :
    refinementCount k * refinementCount l ≤ refinementCount (k + l) := by
  induction l with
  | zero => simp [refinementCount]
  | succ l ih =>
    calc
      refinementCount k * refinementCount (l + 1) =
          (2 * l + 3) * (refinementCount k * refinementCount l) := by
        rw [refinementCount]
        ac_rfl
      _ ≤ (2 * (k + l) + 3) * refinementCount (k + l) :=
        Nat.mul_le_mul (by omega) ih
      _ = refinementCount (k + (l + 1)) := by rw [← Nat.add_assoc, refinementCount]

/-- The product of independent component counts is bounded by the joint count. -/
theorem component_envelope (components : List ℕ) :
    (components.map refinementCount).prod ≤ refinementCount components.sum := by
  induction components with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (Nat.mul_le_mul_left (refinementCount k) ih).trans
      (refinement_envelope k rest.sum)

/-- The marked acceptance probability cannot exceed one. -/
theorem acceptance_probability (components : List ℕ) (marks : ℕ) (hm : 0 < marks) :
    (0 : ℚ) ≤ ((components.map refinementCount).prod : ℚ) /
       ((marks : ℚ) * refinementCount components.sum) ∧
    ((components.map refinementCount).prod : ℚ) /
       ((marks : ℚ) * refinementCount components.sum) ≤ 1 := by
  have hd : 0 < ((marks : ℚ) * refinementCount components.sum) :=
    mul_pos (by exact_mod_cast hm) (by exact_mod_cast refinement_positive components.sum)
  refine ⟨div_nonneg (by positivity) hd.le, (div_le_one₀ hd).2 ?_⟩
  have h := (component_envelope components).trans
    (Nat.le_mul_of_pos_left (refinementCount components.sum) hm)
  exact_mod_cast h

/-- The arithmetic lower bound from avoiding the original local splits. -/
theorem allowed_refinement_bound (k : ℕ) :
    2 ^ (k + 1) ≤ (k + 2) * refinementCount k := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
      _ ≤ 2 * ((k + 2) * refinementCount k) := Nat.mul_le_mul_left _ ih
      _ = (k + 2) * (2 * refinementCount k) := by ac_rfl
      _ ≤ (k + 1 + 2) * ((2 * k + 3) * refinementCount k) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
      _ = (k + 1 + 2) * refinementCount (k + 1) := by rw [refinementCount]

/-- Every matching output has the same unconditioned accepted mass. -/
theorem commuting_output_mass (m r : ℕ) (total : ℚ) (ht : 0 < total) (hr : r ≤ m) :
    (commutingWeight m r : ℚ) / total /
      (m.choose r : ℚ) / (2^r : ℚ) = 1 / total := by
  have hc : (m.choose r : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  push_cast [commutingWeight]
  field_simp [ht.ne', hc]

/-- Mark and resolution multiplicities cancel in the interacting branch. -/
theorem interacting_output_mass (m a r marks resolutions : ℕ) (total : ℚ)
    (ht : 0 < total) (hr : 2 ≤ r) (hm : r ≤ m) (ha : 0 < a)
    (hmarks : 0 < marks) (hres : 0 < resolutions) :
    (interactingWeight m a r : ℚ) / total *
      ((marks : ℚ) / ((a : ℚ) * ((m - 2).choose (r - 2) : ℚ))) /
      (resolutions : ℚ) *
      ((resolutions : ℚ) / ((marks : ℚ) * (refinementCount r : ℚ))) = 1 / total := by
  have hc : ((m - 2).choose (r - 2) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hm 2)).ne'
  have hd : (refinementCount r : ℚ) ≠ 0 := by exact_mod_cast (refinement_positive r).ne'
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hmarks' : (marks : ℚ) ≠ 0 := by exact_mod_cast hmarks.ne'
  have hres' : (resolutions : ℚ) ≠ 0 := by exact_mod_cast hres.ne'
  unfold interactingWeight
  simp only [Nat.not_lt.mpr hr, ite_false]
  push_cast
  field_simp [ht.ne', ha', hc, hd, hmarks', hres']

/-- Conditioning equal positive accepted masses gives the uniform law. -/
theorem condition_on_acceptance {T : Type*} [Fintype T] (W : ℚ)
    (hW : 0 < W) (hsize : 0 < Fintype.card T)
    (mass : T → ℚ) (hMass : ∀ t, mass t = 1 / W) (t : T) :
    mass t / (∑ u : T, mass u) = 1 / (Fintype.card T : ℚ) := by
  have hc : (Fintype.card T : ℚ) ≠ 0 := by exact_mod_cast hsize.ne'
  simp only [hMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hW.ne', hc]

/-- An upper bound for the per-radius interacting overhead bounds the mean attempt count. -/
theorem attempts_upper_bound {R : Type*} [Fintype R]
    (commuting interacting : R → ℚ) (Z bound : ℚ) (hZ : 0 < Z)
    (hLower : (∑ r : R, commuting r) ≤ Z)
    (hBound : 0 ≤ bound)
    (hWeight : ∀ r, interacting r ≤ bound * commuting r) :
    ((∑ r : R, commuting r) + ∑ r : R, interacting r) / Z ≤ 1 + bound := by
  apply (div_le_iff₀ hZ).2
  have h := Finset.sum_le_sum (s := Finset.univ) fun r _ => hWeight r
  rw [← Finset.mul_sum] at h
  linarith [mul_le_mul_of_nonneg_left hLower hBound]

/-- The interacting-to-matching ticket ratio, written with the two-edge choices. -/
theorem proposal_weight_ratio (m a r : ℕ) (hr : 2 ≤ r) (hm : r ≤ m) :
    (interactingWeight m a r : ℚ) / commutingWeight m r =
      (((a : ℚ) * r.choose 2) / (m.choose 2 : ℚ)) *
        ((refinementCount r : ℚ) / 2 ^ r) := by
  have hchoose : (m.choose r : ℚ) * r.choose 2 =
      (m.choose 2 : ℚ) * (m - 2).choose (r - 2) := by
    exact_mod_cast Nat.choose_mul (n := m) hr
  have hmr : (m.choose r : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have hm2 : (m.choose 2 : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hr.trans hm)).ne'
  simp only [interactingWeight, commutingWeight, Nat.not_lt.mpr hr, ite_false, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hmr, hm2]
  linear_combination -(a : ℚ) * (refinementCount r : ℚ) * hchoose

private lemma refinement_ratio_monotone :
    Monotone (fun n : ℕ => (refinementCount n : ℚ) / 2 ^ n) := by
  apply monotone_nat_of_le_succ
  intro n
  change (refinementCount n : ℚ) / 2 ^ n ≤ (refinementCount (n + 1) : ℚ) / 2 ^ (n + 1)
  rw [refinementCount, pow_succ]
  push_cast
  have hn : (2 : ℚ) ≤ 2 * (n : ℚ) + 3 := by linarith [Nat.cast_nonneg (α := ℚ) n]
  calc
    _ = 2 * (refinementCount n : ℚ) / (2 ^ n * 2) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- For radii at most p, the adjacency-pair bound controls each proposal overhead. -/
theorem proposal_overhead (m a r p : ℕ)
    (hr : 2 ≤ r) (hrp : r ≤ p) (hm : r ≤ m) (ha : a ≤ 2 * m) :
    (interactingWeight m a r : ℚ) / commutingWeight m r ≤
      ((2 * (m : ℚ) * p.choose 2) / (m.choose 2 : ℚ)) *
        ((refinementCount p : ℚ) / 2 ^ p) := by
  rw [proposal_weight_ratio m a r hr hm]
  have hac : (a : ℚ) ≤ 2 * (m : ℚ) := by exact_mod_cast ha
  have hrchoose : (r.choose 2 : ℚ) ≤ p.choose 2 := by
    exact_mod_cast Nat.choose_le_choose 2 hrp
  have hfirst :
      ((a : ℚ) * r.choose 2) / (m.choose 2 : ℚ) ≤
        (2 * (m : ℚ) * p.choose 2) / (m.choose 2 : ℚ) :=
    div_le_div_of_nonneg_right (mul_le_mul hac hrchoose (by positivity) (by positivity))
      (by positivity)
  exact mul_le_mul hfirst (refinement_ratio_monotone hrp) (by positivity) (by positivity)

end UniformPECRChallenge
