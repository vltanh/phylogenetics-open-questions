module

public import TaxonSplits.Isolation

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

def posEntry (s : Split n) := Real.sqrt (((opposite s).card : ℝ) / ((s.val.card : ℝ) * n))
def negSize (s : Split n) := Real.sqrt ((s.val.card : ℝ) / (((opposite s).card : ℝ) * n))

lemma split_stats (s : Split n) :
    0 < posEntry s ∧ 0 < negSize s ∧
    (s.val.card : ℝ) * posEntry s = ((opposite s).card : ℝ) * negSize s ∧
    (s.val.card : ℝ) * posEntry s ^ 2 + ((opposite s).card : ℝ) * negSize s ^ 2 = 1 := by
  obtain ⟨ha,hb,hc⟩ := counts s
  have h₁ : 0 < (s.val.card : ℝ) := by exact_mod_cast (show 0 < s.val.card by omega)
  have h₂ : 0 < ((opposite s).card : ℝ) := by exact_mod_cast (show 0 < (opposite s).card by omega)
  have h₃ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : (s.val.card : ℝ) + (opposite s).card = n := by exact_mod_cast hc
  unfold posEntry negSize
  refine ⟨by positivity,by positivity,?_,?_⟩
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  linarith

lemma parts (s : Split n) (v : Fin n → ℝ) :
    ∑ i ∈ s.val, v i + ∑ i ∈ opposite s, v i = ∑ i, v i := by
  rw [add_comm,opposite,sum_sdiff (subset_univ _)]

lemma sv_pos (h : i ∈ s.val) : splitVector s i = posEntry s := by
  simp [splitVector,h,posEntry]

lemma sv_neg (h : i ∈ opposite s) : splitVector s i = -negSize s := by
  simp [splitVector,mem_opp.mp h,negSize]

lemma sv_sums (s : Split n) :
    (∑ i ∈ s.val, splitVector s i) = s.val.card * posEntry s ∧
    (∑ i ∈ opposite s, splitVector s i) = -((opposite s).card * negSize s) := by
  constructor
  · rw [sum_congr rfl (fun _ h => sv_pos h),sum_const,nsmul_eq_mul]
  rw [sum_congr rfl (fun _ h => sv_neg h),sum_const,nsmul_eq_mul,mul_neg]

lemma sv_center (s : Split n) : Centered (splitVector s) := by
  rw [Centered,← parts s,(sv_sums s).1,(sv_sums s).2,(split_stats s).2.2.1,add_neg_cancel]

lemma sv_unit (s : Split n) : dot (splitVector s) (splitVector s) = 1 := by
  unfold dot
  rw [← parts s]
  rw [sum_congr rfl (show ∀ i ∈ s.val, splitVector s i * splitVector s i = posEntry s ^ 2
    from fun i h => by rw [sv_pos h,sq]),sum_congr rfl
    (show ∀ i ∈ opposite s, splitVector s i * splitVector s i = negSize s ^ 2
      from fun i h => by rw [sv_neg h,neg_mul_neg,sq]),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact (split_stats s).2.2.2

def withinEdge (a : ℕ) := 2 * (a.choose 2 : ℝ) / 3

def acrossEdge (s : Split n) :=
  -((s.val.card-1 : ℕ) : ℝ) * (((opposite s).card-1 : ℕ) : ℝ) / 3

lemma coefficient_action (s : Split n) (v : Fin n → ℝ) (i : Fin n) :
    mul (coefficient s) v i =
      if i ∈ s.val then
        withinEdge (opposite s).card * ((∑ j ∈ s.val, v j) - v i) +
        acrossEdge s * ∑ j ∈ opposite s, v j
      else
        acrossEdge s * (∑ j ∈ s.val, v j) +
        withinEdge s.val.card * ((∑ j ∈ opposite s, v j) - v i) := by
  unfold mul
  rw [← parts s]
  have remove (A : Finset (Fin n)) (hi : i ∈ A) :
      ∑ j ∈ A, v j - v i = ∑ j ∈ A.erase i, v j :=
    (eq_sub_of_add_eq (sum_erase_add _ _ hi)).symm
  by_cases hi : i ∈ s.val
  · simp only [hi,↓reduceIte,remove _ hi,mul_sum]
    congr 1
    · rw [← sum_erase_add _ (fun j => coefficient s i j * v j) hi,
        show coefficient s i i = 0 by simp [coefficient],zero_mul,add_zero]
      apply sum_congr rfl
      intro j hj
      obtain ⟨hne,hs⟩ := mem_erase.mp hj
      simp [coefficient,Ne.symm hne,hi,hs,withinEdge]
    apply sum_congr rfl
    intro j hj
    have hne : i ≠ j := fun h => mem_opp.mp hj (h ▸ hi)
    simp [coefficient,hne,hi,mem_opp.mp hj,acrossEdge]
  have hi' := mem_opp.mpr hi
  simp only [hi,↓reduceIte,remove _ hi',mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [coefficient,hne,hi,hj,acrossEdge]
  rw [← sum_erase_add _ (fun j => coefficient s i j * v j) hi',
    show coefficient s i i = 0 by simp [coefficient],zero_mul,add_zero]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hne,hs⟩ := mem_erase.mp hj
  simp [coefficient,Ne.symm hne,hi,mem_opp.mp hs,withinEdge]

lemma centered_orthogonal (s : Split n) (v : Fin n → ℝ) (hv : Centered v)
    (hp : dot v (splitVector s) = 0) :
    (∑ i ∈ s.val, v i) = 0 ∧ (∑ i ∈ opposite s, v i) = 0 := by
  have h := (parts s v).trans hv
  rw [dot,← parts s] at hp
  rw [sum_congr rfl (show ∀ i ∈ s.val, v i * splitVector s i = v i * posEntry s
    from fun _ h => by rw [sv_pos h]),sum_congr rfl
    (show ∀ i ∈ opposite s, v i * splitVector s i = v i * -negSize s
      from fun _ h => by rw [sv_neg h]),← sum_mul,← sum_mul] at hp
  have hz : (∑ i ∈ s.val, v i) * (posEntry s + negSize s) = 0 := by
    linarith [congrArg (· * negSize s) h]
  have hh := (mul_eq_zero.mp hz).resolve_right
    (add_pos (split_stats s).1 (split_stats s).2.1).ne'
  exact ⟨hh,by linarith⟩

/-- `prop:spectral` The unit split contrast has positive eigenvalue and nonpositive centered complement. -/
theorem split_eigenpair {n : ℕ} (s : Split n) :
    Centered (splitVector s) ∧ dot (splitVector s) (splitVector s) = 1 ∧
    (∀ i, mul (coefficient s) (splitVector s) i = splitEigenvalue s * splitVector s i) ∧
    ∀ v, Centered v → dot v (splitVector s) = 0 → dot v (mul (coefficient s) v) ≤ 0 := by
  refine ⟨sv_center s,sv_unit s,?_,?_⟩
  · intro i
    have hc := counts s
    have hh : (s.val.card : ℝ) + (opposite s).card = n := by exact_mod_cast hc.2.2
    rw [coefficient_action,(sv_sums s).1,(sv_sums s).2]
    split
    · rename_i hi
      rw [sv_pos hi,← (split_stats s).2.2.1]
      simp only [withinEdge,acrossEdge,splitEigenvalue,Nat.cast_choose_two,
        Nat.cast_sub (by omega : 1 ≤ s.val.card),Nat.cast_sub (by omega : 1 ≤ (opposite s).card),
        Nat.cast_one,← hh]
      ring
    rename_i hi
    rw [sv_neg (mem_opp.mpr hi),(split_stats s).2.2.1]
    simp only [withinEdge,acrossEdge,splitEigenvalue,Nat.cast_choose_two,
      Nat.cast_sub (by omega : 1 ≤ s.val.card),Nat.cast_sub (by omega : 1 ≤ (opposite s).card),
      Nat.cast_one,← hh]
    ring
  intro v hv hp
  obtain ⟨h₁,h₂⟩ := centered_orthogonal s v hv hp
  apply sum_nonpos
  intro i _
  rw [coefficient_action,h₁,h₂]
  have h (a : ℕ) := mul_nonneg (show 0 ≤ withinEdge a by unfold withinEdge; positivity) (sq_nonneg (v i))
  split <;> linarith [h s.val.card,h (opposite s).card]

end TaxonSplitsProof
