module
public import WindowPooling.PackDefs

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Finset

lemma weight_sum (g : Vote) : ∑ x : Category, weight g x = 128 := by
  fin_cases g <;> decide

lemma wordWeight_sum (L : ℕ) (g : Vote) : (∑ x : Fin L → Category, wordWeight g x) = 128^L := by
  have hh := Fintype.prod_sum (fun _ : Fin L => weight g)
  simpa only [wordWeight,weight_sum,prod_const,card_univ,Fintype.card_fin] using hh.symm

lemma sequence_fraction {L : ℕ} (g : Vote) (x : Fin L → Category) :
    sequenceMass g x = (wordWeight g x:ℚ) / 128^L := by
  have h (a : Category) : emission g a = (weight g a:ℚ)/128 := by
    simp [emission,weight,apply_ite Nat.cast]
  simp only [sequenceMass,h,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    wordWeight,Nat.cast_prod]

lemma tally_le {L : ℕ} (x : Fin L → Category) (g : Vote) : tally x g ≤ L := by
  unfold tally
  apply le_trans (b := ∑ _s : Fin L, 1)
  · exact sum_le_sum fun _ _ => by split <;> decide
  simp

lemma index_formula {L : ℕ} (x : Fin L → Category) (K : ℕ) (i j k : Vote) :
    wordIndex K i j k x + (K+1)*tally x k =
    (K+1)*L + tally x i + K*tally x j := by
  have h (a : Category) :
      monomial K i j k a + (K+1)*(if a = k.succ then 1 else 0) =
      (K+1) + (if a = i.succ then 1 else 0) + K*(if a = j.succ then 1 else 0) := by
    unfold monomial
    split_ifs <;> simp <;> omega
  have he := sum_congr (s₁ := (univ : Finset (Fin L))) rfl (fun s _ => h (x s))
  simpa only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    wordIndex,tally,mul_comm L,add_mul] using he

lemma category_set (i j k : Vote) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (univ : Finset Category) = {0,i.succ,j.succ,k.succ} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [hij,hik,hjk,Category,Ne.symm,Fin.succ_ne_zero]

lemma site_expansion (B K : ℕ) (g i j k : Vote) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sitePoly B K g i j k = ∑ a : Category, weight g a * B^monomial K i j k a := by
  rw [category_set i j k hij hik hjk]
  have hw : weight g 0 = 93 := by simp [weight]
  have h0 (v : Vote) : (0:Category) ≠ v.succ := Ne.symm (Fin.succ_ne_zero _)
  rw [sum_insert (by simp [h0]),sum_insert (by simp [hij,hik]),sum_insert (by simp [hjk]),sum_singleton]
  simp [sitePoly,monomial,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk,hw,h0,
    Nat.add_comm, Nat.mul_comm]
  ring_nf

lemma word_expansion (L B K : ℕ) (g i j k : Vote) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sitePoly B K g i j k ^ L =
    ∑ x : Fin L → Category, wordWeight g x * B ^ wordIndex K i j k x := by
  rw [site_expansion B K _ _ _ _ hij hik hjk]
  have hh := Fintype.prod_sum
    (fun _ : Fin L => fun a : Category => weight g a * B^monomial K i j k a)
  simpa only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_pow_eq_pow_sum,
    wordWeight,wordIndex] using hh

end WindowPoolingProof
