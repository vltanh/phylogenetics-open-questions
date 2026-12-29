module

public import CharacterEvidence.Defs

@[expose] public section

open scoped BigOperators

namespace CharacterEvidence

private abbrev active {m : ℕ} (x : Profile m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => 0 < (x.val i).val)

private theorem active_sum {m : ℕ} (x : Profile m) :
    (∑ i ∈ active x, (x.val i).val) = m := by
  unfold active
  rw [Finset.sum_filter]
  calc
    _ = ∑ i, (x.val i).val := by
      apply Finset.sum_congr rfl
      intro i _
      split
      · rfl
      · omega
    _ = m := x.property

private theorem pair_sum_active {m : ℕ} (x : Profile m) :
    (∑ i, ((Nat.choose (x.val i).val 2 : ℕ) : ℝ)) =
      ∑ i ∈ active x, ((Nat.choose (x.val i).val 2 : ℕ) : ℝ) := by
  unfold active
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rfl
  · have hz : (x.val i).val = 0 := by omega
    simp [hz]

theorem block_count_bounds {m : ℕ} (hm : 0 < m) (x : Profile m) :
    1 ≤ blockCount x ∧ blockCount x ≤ m := by
  change 1 ≤ (active x).card ∧ (active x).card ≤ m
  refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp)⟩
  by_contra! hz
  have h : active x = ∅ := Finset.card_eq_zero.mp (by omega)
  have hs := active_sum x
  simp [h] at hs
  omega

/-- With a fixed block count, one large block gives an upper same-block pair share. -/
theorem pair_share_le_concentrated {m : ℕ} (x : Profile m) :
    pairShare x ≤ concentratedShare m (blockCount x) := by
  classical
  let k := blockCount x
  let e (i : Fin m) := ((x.val i).val : ℝ) - 1
  let E := ∑ i ∈ active x, e i
  have he (i : Fin m) (hi : i ∈ active x) : 0 ≤ e i := by
    have hp := (Finset.mem_filter.mp hi).2
    exact sub_nonneg.mpr (by exact_mod_cast hp)
  have hk : k ≤ m := (Finset.card_filter_le _ _).trans (by simp)
  have hE : E = (m : ℝ) - k := by
    have hsum : (∑ i ∈ active x, ((x.val i).val : ℝ)) = m := by exact_mod_cast active_sum x
    simp only [E, e, Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hsq : (∑ i ∈ active x, e i ^ 2) ≤ E ^ 2 := by
    calc
      _ ≤ ∑ i ∈ active x, e i * E := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum he hi) (he i hi)
      _ = _ := by rw [← Finset.sum_mul, ← pow_two]
  have hpairs : (∑ i, ((Nat.choose (x.val i).val 2 : ℕ) : ℝ)) =
      ∑ i ∈ active x, (e i ^ 2 + e i) / 2 := by
    rw [pair_sum_active]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_choose_two]
    unfold e
    ring
  unfold pairShare concentratedShare
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (∑ i, ((Nat.choose (x.val i).val 2 : ℕ) : ℝ)) ≤ (Nat.choose (m-k+1) 2 : ℝ)
  rw [hpairs, ← Finset.sum_div, Finset.sum_add_distrib, Nat.cast_choose_two]
  push_cast [Nat.cast_sub hk]
  change ((∑ i ∈ active x, e i ^ 2) + E) / 2 ≤
    ((m : ℝ) - k + 1) * ((m : ℝ) - k + 1 - 1) / 2
  rw [← hE]
  nlinarith

/-- Balancing the sizes gives a lower same-block pair share for a fixed block count. -/
theorem balanced_share_le_pair {m : ℕ} (hm : 0 < m) (x : Profile m) :
    balancedShare m (blockCount x) ≤ pairShare x := by
  let k := blockCount x
  let q := m / k
  let v := m % k
  have hk : 0 < k := (block_count_bounds hm x).1
  have hv : v < k := Nat.mod_lt _ hk
  have hdivision : (m : ℝ) = (k : ℝ) * q + v := by
    exact_mod_cast (Nat.div_add_mod m k).symm
  have hchange : (m : ℝ) - k * q = v := by linarith
  have hpoint (i : Fin m) :
      (Nat.choose q 2 : ℝ) + q * (((x.val i).val : ℝ) - q) ≤
        (Nat.choose (x.val i).val 2 : ℝ) := by
    let s := (x.val i).val
    have hsign : 0 ≤ ((s : ℝ) - q) * ((s : ℝ) - q - 1) := by
      rcases le_or_gt s q with hs | hs
      · have hs' : (s : ℝ) ≤ q := by exact_mod_cast hs
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hs' : (q : ℝ) + 1 ≤ s := by exact_mod_cast hs
        exact mul_nonneg (by linarith) (by linarith)
    change (Nat.choose q 2 : ℝ) + q * ((s : ℝ) - q) ≤ (Nat.choose s 2 : ℝ)
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    nlinarith
  have hsum : (∑ i ∈ active x, ((x.val i).val : ℝ)) = m := by exact_mod_cast active_sum x
  have hcost : (∑ i ∈ active x, ((Nat.choose q 2 : ℝ) + q * (((x.val i).val : ℝ) - q))) =
      (k : ℝ) * (Nat.choose q 2 : ℝ) + q * ((m : ℝ) - k * q) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rfl
  have hstep : (Nat.choose (q + 1) 2 : ℝ) = (Nat.choose q 2 : ℝ) + q := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    ring
  have hs := Finset.sum_le_sum (s := active x) fun i _ => hpoint i
  rw [hcost, hchange] at hs
  unfold balancedShare pairShare
  change (((k-v) * Nat.choose q 2 + v * Nat.choose (q + 1) 2 : ℕ) : ℝ) /
    (Nat.choose m 2 : ℝ) ≤
      ((∑ i, Nat.choose (x.val i).val 2 : ℕ) : ℝ) / (Nat.choose m 2 : ℝ)
  push_cast [Nat.cast_sub hv.le]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pair_sum_active, hstep]
  convert hs using 1
  ring

noncomputable def mixProfiles {m : ℕ} (x y : Profile m) (t : ℝ) : Profile m → ℝ := by
  classical
  exact fun z => (if z = x then 1 - t else 0) + (if z = y then t else 0)

theorem mix_profiles_law {m : ℕ} (x y : Profile m) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ProfileLaw (mixProfiles x y t) := by
  classical
  constructor
  · intro z
    unfold mixProfiles
    split_ifs <;> linarith
  · simp [mixProfiles, Finset.sum_add_distrib]

theorem mix_profiles_mean {m : ℕ} (x y : Profile m) (t : ℝ) :
    meanShare (mixProfiles x y t) = (1 - t) * pairShare x + t * pairShare y := by
  classical
  simp [meanShare, mixProfiles, add_mul, ite_mul, Finset.sum_add_distrib]

theorem mix_profiles_likelihood {m : ℕ} (x y : Profile m) (t p : ℝ) :
    likelihood (mixProfiles x y t) p = (1 - t) * p ^ blockCount x + t * p ^ blockCount y := by
  classical
  simp [likelihood, mixProfiles, add_mul, ite_mul, Finset.sum_add_distrib]

theorem likelihood_pos {m : ℕ} (w : Profile m → ℝ) (hw : ProfileLaw w)
    (b : ℝ) (hb : 0 < b) : 0 < likelihood w b := by
  have hpositive : ∃ x, 0 < w x := by
    by_contra! h
    have hzero : (∑ x, w x) = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (h x) (hw.1 x)
    linarith [hw.2]
  obtain ⟨x, hx⟩ := hpositive
  exact (mul_pos hx (pow_pos hb _)).trans_le
    (Finset.single_le_sum (f := fun y => w y * b ^ blockCount y)
      (fun y _ => mul_nonneg (hw.1 y) (pow_nonneg hb.le _)) (Finset.mem_univ x))

/-- A pointwise linear bound with the prescribed mean bounds the likelihood ratio. -/
theorem likelihood_ratio_upper {m : ℕ} (w : Profile m → ℝ) (hw : ProfileLaw w)
    (a b c upper slope : ℝ) (hb : 0 < b) (hc : meanShare w = c)
    (h : ∀ x : Profile m, a ^ blockCount x - upper * b ^ blockCount x ≤
      slope * (pairShare x - c)) :
    likelihood w a / likelihood w b ≤ upper := by
  apply (div_le_iff₀ (likelihood_pos w hw b hb)).mpr
  have hs :
      (∑ x, w x * (a ^ blockCount x - upper * b ^ blockCount x)) ≤
        ∑ x, w x * (slope * (pairShare x - c)) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw.1 x)
  have hleft :
      (∑ x, w x * (a ^ blockCount x - upper * b ^ blockCount x)) =
        likelihood w a - upper * likelihood w b := by
    unfold likelihood
    rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hright : (∑ x, w x * (slope * (pairShare x - c))) = 0 := by
    calc
      _ = ∑ x, slope * (w x * pairShare x - c * w x) := by
        exact Finset.sum_congr rfl fun x _ => by ring
      _ = slope * (meanShare w - c * ∑ x, w x) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      _ = 0 := by rw [hc, hw.2]; ring
  rw [hleft, hright] at hs
  linarith

end CharacterEvidence
