import TkfComposition.Alphabet

namespace TkfComposition

theorem length_geometric_inverse_jet (c : ℝ) :
    LengthJet.mul (LengthJet.affine (-c)) (LengthJet.geometric c) = LengthJet.unit := by
  apply LengthJet.ext <;>
    dsimp [LengthJet.mul, LengthJet.affine, LengthJet.geometric, LengthJet.unit] <;> ring

theorem length_cumulants_add (u v : LengthJet) :
    (LengthJet.mul u v).second = u.second + v.second ∧
    (LengthJet.mul u v).third = u.third + v.third := by
  dsimp [LengthJet.mul, LengthJet.second, LengthJet.third]
  constructor <;> ring

theorem length_family_jet (β c : ℝ) :
    (LengthJet.family β c).n = β ∧
    (LengthJet.family β c).second = c ^ 2 - h β c ^ 2 ∧
    (LengthJet.family β c).third = 2 * (c ^ 3 + h β c ^ 3) := by
  dsimp [LengthJet.family, LengthJet.mul, LengthJet.affine,
    LengthJet.geometric, LengthJet.second, LengthJet.third, h]
  constructor
  · ring
  constructor <;> ring

theorem root_length_jet_moments (M : ℕ) (β c : ℝ) :
    (rootLengthJet β c M).n = meanLength M β ∧
    (rootLengthJet β c M).second = secondLength M β c ∧
    (rootLengthJet β c M).third = thirdLength M β c := by
  induction M with
  | zero =>
      simp [rootLengthJet, LengthJet.unit, LengthJet.second, LengthJet.third,
        meanLength, secondLength, thirdLength]
  | succ M ih =>
      obtain ⟨hn, hnn, hnnn⟩ := ih
      have hf := length_family_jet β c
      have ha := length_cumulants_add (LengthJet.family β c) (rootLengthJet β c M)
      change (LengthJet.mul (LengthJet.family β c) (rootLengthJet β c M)).n = _ ∧ _
      constructor
      · change (LengthJet.family β c).n + (rootLengthJet β c M).n = _
        rw [hf.1, hn]
        simp only [meanLength, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
        ring
      constructor
      · change (LengthJet.mul (LengthJet.family β c) (rootLengthJet β c M)).second = _
        rw [ha.1, hf.2.1, hnn]
        simp only [secondLength, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
        ring
      · change (LengthJet.mul (LengthJet.family β c) (rootLengthJet β c M)).third = _
        rw [ha.2, hf.2.2, hnnn]
        simp only [thirdLength, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
        ring

theorem length_jet_observable (M : ℕ) (β c : ℝ) :
    lengthJetObservable M β c = lengthObservable M β c := by
  obtain ⟨hn, hnn, hnnn⟩ := root_length_jet_moments M β c
  simp only [lengthJetObservable, lengthObservable, hn, hnn, hnnn]

theorem length_discriminant {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    2 * thirdLength M β c / meanLength M β -
      3 * (secondLength M β c / meanLength M β) ^ 2 = β ^ 2 := by
  unfold thirdLength secondLength meanLength h
  field_simp [ne_of_gt hM, ne_of_gt hβ]
  ring

theorem length_beta_inverse {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    recoverLengthBeta (meanLength M β) (secondLength M β c) (thirdLength M β c) = β := by
  unfold recoverLengthBeta
  rw [length_discriminant hM hβ c]
  exact Real.sqrt_sq (le_of_lt hβ)

theorem length_c_inverse {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    recoverLengthC (meanLength M β) (secondLength M β c) (thirdLength M β c) = c := by
  unfold recoverLengthC
  rw [length_beta_inverse hM hβ c]
  unfold meanLength secondLength h
  field_simp [ne_of_gt hM, ne_of_gt hβ]
  ring

theorem ancestor_length_inverse {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    recoverAncestorLength (meanLength M β) (secondLength M β c) (thirdLength M β c) = M := by
  unfold recoverAncestorLength
  rw [length_beta_inverse hM hβ c]
  simp [meanLength, ne_of_gt hβ]

/-- Complete injectivity on the positive-length/positive-mean domain, without
any exclusion of criticality or zero deletion. -/
theorem length_fibres {M L β γ c k : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hβ : 0 < β) (hγ : 0 < γ) :
    lengthObservable M β c = lengthObservable L γ k ↔ M = L ∧ β = γ ∧ c = k := by
  constructor
  · intro heq
    have hb := congrArg (fun v : ℝ × ℝ × ℝ => recoverLengthBeta v.1 v.2.1 v.2.2) heq
    have hc := congrArg (fun v : ℝ × ℝ × ℝ => recoverLengthC v.1 v.2.1 v.2.2) heq
    have hm := congrArg (fun v : ℝ × ℝ × ℝ => recoverAncestorLength v.1 v.2.1 v.2.2) heq
    change recoverLengthBeta (meanLength M β) (secondLength M β c) (thirdLength M β c) =
      recoverLengthBeta (meanLength L γ) (secondLength L γ k) (thirdLength L γ k) at hb
    change recoverLengthC (meanLength M β) (secondLength M β c) (thirdLength M β c) =
      recoverLengthC (meanLength L γ) (secondLength L γ k) (thirdLength L γ k) at hc
    change recoverAncestorLength (meanLength M β) (secondLength M β c) (thirdLength M β c) =
      recoverAncestorLength (meanLength L γ) (secondLength L γ k) (thirdLength L γ k) at hm
    rw [length_beta_inverse hM hβ c, length_beta_inverse hL hγ k] at hb
    rw [length_c_inverse hM hβ c, length_c_inverse hL hγ k] at hc
    rw [ancestor_length_inverse hM hβ c, ancestor_length_inverse hL hγ k] at hm
    exact ⟨hm, hb, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem indel_c_pos {birth death : ℝ} (hb : 0 < birth) : 0 < indelC birth death := by
  by_cases heq : birth = death
  · simpa [indelC, heq] using hb
  · have hdiff : birth - death ≠ 0 := sub_ne_zero.mpr heq
    rw [indelC, if_neg heq]
    by_cases hpos : 0 < birth - death
    · exact div_pos (mul_pos hb (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos))) hpos
    · have hneg : birth - death < 0 := by
        by_contra hn
        exact hdiff (le_antisymm (le_of_not_gt hpos) (le_of_not_gt hn))
      exact div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg hb (sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg))) hneg

theorem scaled_indel_inverse (birth death : ℝ) :
    recoverBirth (indelBeta birth death) (indelC birth death) = birth ∧
    recoverDeath (indelBeta birth death) (indelC birth death) = death := by
  have hbirth : recoverBirth (indelBeta birth death) (indelC birth death) = birth := by
    by_cases heq : birth = death
    · simp [recoverBirth, indelBeta, indelC, heq]
    · have hdiff : birth - death ≠ 0 := sub_ne_zero.mpr heq
      have hexp : Real.exp (birth - death) ≠ 1 := by
        intro hh
        have hh' := congrArg Real.log hh
        rw [Real.log_exp, Real.log_one] at hh'
        exact hdiff hh'
      simp only [recoverBirth, indelBeta, indelC, if_neg heq, if_neg hexp, Real.log_exp]
      field_simp [hdiff, sub_ne_zero.mpr hexp] <;> ring
  refine ⟨hbirth, ?_⟩
  unfold recoverDeath
  rw [hbirth]
  simp only [indelBeta, Real.log_exp]
  ring

theorem critical_indel_inverse (rate : ℝ) :
    indelBeta rate rate = 1 ∧ indelC rate rate = rate ∧
    recoverBirth 1 rate = rate ∧ recoverDeath 1 rate = rate := by
  simp [indelBeta, indelC, recoverBirth, recoverDeath]

end TkfComposition
