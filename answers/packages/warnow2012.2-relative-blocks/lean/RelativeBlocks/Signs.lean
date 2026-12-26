module
public import RelativeBlocks.SignDefs
public import RelativeBlocks.Endpoint

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma product_mean {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Y : ℕ → Ω → ℝ} (h : orthogonal ν Y) (A B : Finset ℕ) :
    Integrable (fun w => (∑ i ∈ A, Y i w) * (∑ j ∈ B, Y j w)) ν ∧
      (∫ w, (∑ i ∈ A, Y i w) * (∑ j ∈ B, Y j w) ∂ν) =
        ((A ∩ B).card:ℝ) * ν.real Set.univ := by
  have hi (i) := integrable_finsetSum B (fun j _ => (h i j).1)
  simp only [sum_mul]
  simp only [mul_sum]
  refine ⟨integrable_finsetSum A fun i _ => hi i, ?_⟩
  rw [integral_finsetSum A (fun i _ => hi i)]
  have he (i) : (∫ w, ∑ j ∈ B, Y i w * Y j w ∂ν) =
      if i ∈ B then ν.real Set.univ else 0 := by
    rw [integral_finsetSum B (fun j _ => (h i j).1)]
    simp only [fun j => (h i j).2,sum_ite_eq]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul]
  rw [show A.filter (fun x => x ∈ B) = A ∩ B by ext; simp]

lemma difference_mean {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Y : ℕ → Ω → ℝ} (h : orthogonal ν Y) (A B : Finset ℕ) :
    Integrable (fun w => ((∑ i ∈ A, Y i w) - (∑ i ∈ B, Y i w))^2) ν ∧
      (∫ w, ((∑ i ∈ A, Y i w) - (∑ i ∈ B, Y i w))^2 ∂ν) =
        (A.card+B.card-2*((A ∩ B).card:ℝ)) * ν.real Set.univ := by
  obtain ⟨ha,ea⟩ := product_mean h A A
  obtain ⟨hb,eb⟩ := product_mean h B B
  obtain ⟨hab,eab⟩ := product_mean h A B
  have ht (a b : ℝ) : (a-b)^2 = a*a + b*b - 2*(a*b) := by ring
  simp_rw [ht]
  refine ⟨(ha.fun_add hb).sub (hab.const_mul 2), ?_⟩
  rw [integral_sub (ha.fun_add hb) (hab.const_mul 2),integral_add ha hb,integral_const_mul,
    ea,eb,eab,inter_self,inter_self]
  ring

lemma discrepancy_card (a b c d : ℕ) :
    (↑(Ico a b).card:ℝ)+(Ico c d).card - 2*((Ico a b ∩ Ico c d).card:ℝ) ≤
      |(a:ℝ)-c| + |(b:ℝ)-d| := by
  have h : (Ico a b).card + (Ico c d).card ≤
      (a-c)+(c-a)+(b-d)+(d-b)+2*(Ico a b ∩ Ico c d).card := by
    rw [Ico_inter_Ico,Nat.card_Ico,Nat.card_Ico,Nat.card_Ico]
    omega
  have he (i j : ℕ) : |(i:ℝ)-j| = ((i-j:ℕ):ℝ) + (j-i:ℕ) := by
    rcases le_total i j with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero,zero_add,abs_of_nonpos]
      · ring
      · exact sub_nonpos.mpr (by exact_mod_cast h)
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h,Nat.cast_zero,add_zero,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [he,he,sub_le_iff_le_add,← add_assoc]
  exact_mod_cast h

/-- `lem:signs` With endpoint displacement at most D the expected squared error is at most 2bD. -/
theorem discrepancy_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Y : ℕ → Ω → ℝ} (h : orthogonal ν Y) (R : ℕ → ℕ) (k b : ℕ) (D : ℝ)
    (hd : closeCuts k b R D) :
    Integrable (fun w => energy b (mismatch R k b Y w)) ν ∧
      (∫ w, energy b (mismatch R k b Y w) ∂ν) ≤ (2*b*D) * ν.real Set.univ := by
  let A := fun j => bin (R k) b j
  let B := fun j => Ico (R (cut k b j)) (R (cut k b (j+1)))
  have hi (j) : Integrable (fun w => mismatch R k b Y w j ^ 2) ν :=
    (difference_mean h (A j) (B j)).1
  unfold energy
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  rw [integral_finsetSum (range b) (fun j _ => hi j)]
  have he (j) (hj : j ∈ range b) :
      (∫ w, mismatch R k b Y w j ^ 2 ∂ν) ≤ (D+D)*ν.real Set.univ := by
    refine (difference_mean h (A j) (B j)).2.trans_le ?_
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    exact (discrepancy_card _ _ _ _).trans
      (add_le_add (hd j (mem_range.mp hj).le) (hd _ (mem_range.mp hj)))
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end RelativeBlocksProof
