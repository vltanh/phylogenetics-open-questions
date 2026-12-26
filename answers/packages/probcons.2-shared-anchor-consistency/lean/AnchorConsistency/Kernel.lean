import AnchorConsistency.Defs

noncomputable section
open scoped BigOperators Matrix
namespace AnchorConsistency
variable {S R : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype R] [DecidableEq R]

 theorem count_pos (A : Type*) [Fintype A] [Nonempty A] : (0 : ℝ) < Fintype.card A := by
  exact_mod_cast Fintype.card_pos

 theorem indicator_nonnegative (owner : R → S) (s : S) (r : R) :
    0 ≤ fiberIndicator owner s r := by
  unfold fiberIndicator
  split_ifs <;> norm_num

 theorem fiber_partition (owner : R → S) (f : R → ℝ) :
    ∑ s : S, fiberSum owner s f = ∑ r : R, f r := by
  classical
  unfold fiberSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  simp [fiberIndicator, eq_comm]

 theorem fiber_sum_linear {J : Type*} [Fintype J] (owner : R → S) (s : S)
    (f : J → R → ℝ) :
    fiberSum owner s (fun r => ∑ j : J, f j r) = ∑ j : J, fiberSum owner s (f j) := by
  simp only [fiberSum, Finset.mul_sum]
  rw [Finset.sum_comm]

 theorem fiber_const_mul (owner : R → S) (s : S) (c : ℝ) (f : R → ℝ) :
    fiberSum owner s (fun r => c * f r) = c * fiberSum owner s f := by
  simp only [fiberSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

 theorem fiber_nonnegative (owner : R → S) (s : S) (f : R → ℝ)
    (hf : ∀ r, 0 ≤ f r) : 0 ≤ fiberSum owner s f := by
  exact Finset.sum_nonneg (fun r hr => mul_nonneg (indicator_nonnegative owner s r) (hf r))

 theorem fiber_reset (owner : R → S) (A : Matrix R R ℝ) (a : R) (s : S) :
    fiberSum owner s (resetIdentity owner A a) =
      if owner a = s then 1 else fiberSum owner s (A a) := by
  classical
  by_cases h : owner a = s
  · rw [if_pos h]
    have heq : (fun b => fiberIndicator owner s b * resetIdentity owner A a b) =
        (fun b => if b = a then (1 : ℝ) else 0) := by
      funext b
      by_cases hab : b = a
      · subst b
        simp [fiberIndicator, resetIdentity, h]
      · by_cases hb : owner b = s
        · have hh : owner a = owner b := h.trans hb.symm
          simp [fiberIndicator, resetIdentity, hb, hh, hab, Ne.symm hab]
        · simp [fiberIndicator, hb, hab]
    unfold fiberSum
    rw [heq]
    simp
  · rw [if_neg h]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hb' : owner b = s
    · have hh : owner a ≠ owner b := fun he => h (he.trans hb')
      simp [fiberIndicator, resetIdentity, hb', h]
    · simp [fiberIndicator, hb']

 theorem kernel_entry_le_one (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (a b : R) : P a b ≤ 1 := by
  have hsingle : P a b ≤ fiberSum owner (owner b) (P a) := by
    have h := Finset.single_le_sum
      (fun r (_ : r ∈ (Finset.univ : Finset R)) =>
        mul_nonneg (indicator_nonnegative owner (owner b) r) (hP.nonneg a r))
      (Finset.mem_univ b)
    simpa [fiberIndicator, fiberSum] using h
  exact hsingle.trans (hP.row a (owner b))

 theorem kernel_total_row (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (a : R) : ∑ r : R, P a r ≤ Fintype.card S := by
  rw [← fiber_partition owner (P a)]
  calc
    ∑ s : S, fiberSum owner s (P a) ≤ ∑ _s : S, (1 : ℝ) :=
      Finset.sum_le_sum (fun s hs => hP.row a s)
    _ = Fintype.card S := by simp

 theorem kernel_total_column (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (b : R) : ∑ r : R, P r b ≤ Fintype.card S := by
  calc
    ∑ r : R, P r b = ∑ r : R, P b r := by
      apply Finset.sum_congr rfl
      intro r hr
      exact hP.symmetric r b
    _ ≤ Fintype.card S := kernel_total_row owner P hP b

 theorem anchor_nonnegative (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (s : S) (a b : R) : 0 ≤ anchorProduct owner P s a b := by
  exact Finset.sum_nonneg (fun r hr =>
    mul_nonneg (mul_nonneg (indicator_nonnegative owner s r) (hP.nonneg a r)) (hP.nonneg r b))

 theorem anchor_le_one (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (s : S) (a b : R) : anchorProduct owner P s a b ≤ 1 := by
  calc
    anchorProduct owner P s a b ≤ fiberSum owner s (P a) := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_of_le_one_right
        (mul_nonneg (indicator_nonnegative owner s r) (hP.nonneg a r))
        (kernel_entry_le_one owner P hP r b)
    _ ≤ 1 := hP.row a s

 theorem anchor_symmetric (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (s : S) (a b : R) :
    anchorProduct owner P s a b = anchorProduct owner P s b a := by
  apply Finset.sum_congr rfl
  intro r hr
  rw [hP.symmetric a r, hP.symmetric r b]
  ring

 theorem anchor_row_identity (owner : R → S) (P : Matrix R R ℝ) (a : R) (s y : S) :
    fiberSum owner y (anchorProduct owner P s a) =
      ∑ r : R, fiberIndicator owner s r * P a r * fiberSum owner y (P r) := by
  unfold anchorProduct
  rw [fiber_sum_linear]
  apply Finset.sum_congr rfl
  intro r hr
  exact fiber_const_mul owner y _ _

 theorem anchor_row (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (a : R) (s y : S) :
    fiberSum owner y (anchorProduct owner P s a) ≤ 1 := by
  rw [anchor_row_identity]
  calc
    ∑ r : R, fiberIndicator owner s r * P a r * fiberSum owner y (P r) ≤
        ∑ r : R, fiberIndicator owner s r * P a r := by
      apply Finset.sum_le_sum
      intro r hr
      exact mul_le_of_le_one_right
        (mul_nonneg (indicator_nonnegative owner s r) (hP.nonneg a r)) (hP.row r y)
    _ ≤ 1 := hP.row a s

 theorem anchor_partition (owner : R → S) (P : Matrix R R ℝ) (a b : R) :
    ∑ s : S, anchorProduct owner P s a b = (P * P) a b := by
  unfold anchorProduct
  rw [Finset.sum_comm, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r hr
  simp [fiberIndicator, eq_comm]

 theorem average_valid {J : Type*} [Fintype J] [Nonempty J]
    (owner : R → S) (P : Matrix R R ℝ) (hP : ValidKernel owner P) (z : J → S) :
    ValidKernel owner (resetIdentity owner (fun a b =>
      (∑ j : J, anchorProduct owner P (z j) a b) / Fintype.card J)) := by
  classical
  let Q : Matrix R R ℝ := fun a b =>
    (∑ j : J, anchorProduct owner P (z j) a b) / Fintype.card J
  have hc := count_pos J
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    unfold resetIdentity
    split_ifs <;> try norm_num
    exact div_nonneg (Finset.sum_nonneg (fun j hj => anchor_nonnegative owner P hP (z j) a b)) hc.le
  · intro a b
    by_cases hab : owner a = owner b
    · simp only [resetIdentity, ite_eq_left hab, ite_eq_left hab.symm]
      by_cases h : a = b
      · subst b
        rfl
      · simp [h, Ne.symm h]
    · have hba : owner b ≠ owner a := Ne.symm hab
      simp only [resetIdentity, if_neg hab, if_neg hba]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact anchor_symmetric owner P hP (z j) a b
  · intro a b hab
    simp [resetIdentity, hab]
  · intro a y
    change fiberSum owner y (resetIdentity owner Q a) ≤ 1
    rw [fiber_reset owner Q a y]
    split_ifs
    · exact le_rfl
    · have hfun : (fun b => (∑ j : J, anchorProduct owner P (z j) a b) / Fintype.card J) =
          (fun b => (Fintype.card J : ℝ)⁻¹ * ∑ j : J, anchorProduct owner P (z j) a b) := by
        funext b
        rw [div_eq_mul_inv, mul_comm]
      change fiberSum owner y (fun b => (∑ j : J, anchorProduct owner P (z j) a b) / Fintype.card J) ≤ 1
      rw [hfun, fiber_const_mul, fiber_sum_linear]
      calc
        (Fintype.card J : ℝ)⁻¹ * ∑ j : J, fiberSum owner y (anchorProduct owner P (z j) a) ≤
            (Fintype.card J : ℝ)⁻¹ * ∑ _j : J, (1 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
          exact Finset.sum_le_sum (fun j hj => anchor_row owner P hP a (z j) y)
        _ = 1 := by simp [hc.ne']

 theorem consistency_valid (owner : R → S) (P : Matrix R R ℝ) (hP : ValidKernel owner P) :
    ValidKernel owner (consistency owner P) :=
  average_valid owner P hP id

 theorem sampled_valid {k : ℕ} (hk : 0 < k) (owner : R → S)
    (P : Matrix R R ℝ) (hP : ValidKernel owner P) (z : Fin k → S) :
    ValidKernel owner (sampledKernel owner P z) := by
  letI : NeZero k := ⟨Nat.ne_of_gt hk⟩
  simpa [sampledKernel] using average_valid owner P hP z

 theorem consistency_matrix (owner : R → S) (P : Matrix R R ℝ) :
    consistency owner P = resetIdentity owner ((Fintype.card S : ℝ)⁻¹ • (P * P)) := by
  ext a b
  simp only [consistency, resetIdentity, anchor_partition, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> try rfl
  rw [div_eq_mul_inv, mul_comm]

 theorem iterate_valid (owner : R → S) (P : Matrix R R ℝ)
    (hP : ValidKernel owner P) (r : ℕ) : ValidKernel owner (iterateConsistency owner r P) := by
  induction r with
  | zero => exact hP
  | succ r ih => exact consistency_valid owner _ ih

end AnchorConsistency
