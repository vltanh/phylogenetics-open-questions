module
public import WindowPooling.CopyDefs
public import WindowPooling.Exact
public import WindowPooling.Tilt

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Finset

lemma vote_total (c : Vote → ℕ) : ∑ k, voteMass c k = 1 := by
  obtain ⟨k,hk,h⟩ := exists_max_image (univ : Finset Vote) c univ_nonempty
  have hp : 0 < (winners c).card := card_pos.mpr
    ⟨_,mem_filter.mpr ⟨hk,fun i => h i (mem_univ _)⟩⟩
  have ht : 0 < ((winners c).card:ℚ) := by positivity
  rw [show (∑ k, voteMass c k) = (∑ _k ∈ winners c, (1:ℚ) / (winners c).card) by
    simp only [voteMass,← sum_filter,filter_mem_eq_inter,univ_inter]]
  simp [ht.ne']

lemma mixed_total (N M : ℕ) (g h : Vote) : ∑ k, mixedWin N M g h k = 1 := by
  unfold mixedWin
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset Vote)) (t := (univ : Finset (Fin M → Category)))]
  simp only [← mul_sum,vote_total,mul_one,mass_total]

lemma mixed_swap (L : ℕ) (g h k : Vote) : mixedWin L L g h k = mixedWin L L h g k := by
  unfold mixedWin
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [add_comm (tally x _) (tally y _),mul_comm (sequenceMass g x)]

lemma weight_label (σ : Equiv.Perm Vote) (g i : Vote) :
    weight (σ g) (σ i).succ = weight g i.succ := by
  simp [weight,σ.injective.eq_iff]

lemma mixed_permute (N M : ℕ) (g h k : Vote) (σ : Equiv.Perm Vote) :
    mixedWin N M (σ g) (σ h) (σ k) = mixedWin N M g h k := by
  obtain ⟨i,j,hij,hik,hjk⟩ : ∃ i j : Vote, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases k <;> decide
  rw [packed_fraction N M _ _ i j k hij hik hjk,
    packed_fraction N M _ _ (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hik)
      (σ.injective.ne hjk)]
  simp only [packedWins,sitePoly,weight_label]

lemma mixed_clean (N M : ℕ) (g : Vote) : mixedWin N M g g g = cleanWin (N+M) := by
  have h := mixed_permute N M 0 0 0 (Equiv.swap 0 g)
  simp only [Equiv.swap_apply_left] at h
  rw [h,packed_fraction N M 0 0 1 2 0 (by decide) (by decide) (by decide),clean_fraction]
  simp only [packedWins,add_zero,pow_zero,mul_one,← pow_add]

lemma mixed_clean_other (N M : ℕ) (g k : Vote) (hgk : g ≠ k) :
    mixedWin N M g g k = (1-cleanWin (N+M))/2 := by
  obtain ⟨i,hig,hik⟩ : ∃ i : Vote, i ≠ g ∧ i ≠ k := by
    fin_cases g <;> fin_cases k <;> decide
  have h := mixed_permute N M g g k (Equiv.swap k i)
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hgk hig.symm] at h
  have hh := mixed_total N M g g
  rw [vote_set g k i hgk hig.symm hik.symm,sum_insert (by simp [hgk,hig.symm]),
    sum_insert (by simp [hik.symm]),sum_singleton,mixed_clean,h] at hh
  linarith

lemma mixed_third (L : ℕ) (g h k : Vote) (hgh : g ≠ h) (hgk : g ≠ k) (hhk : h ≠ k) :
    mixedWin L L g h k = thirdWin L := by
  rw [packed_fraction L L g h g h k hgh hgk hhk,third_fraction]
  simp [packedWins,sitePoly,weight,hgh,hgh.symm,hgk.symm,hhk.symm]

lemma mixed_first (L : ℕ) (g h : Vote) (hgh : g ≠ h) :
    mixedWin L L g h g = (1-thirdWin L)/2 := by
  obtain ⟨k,hgk,hhk⟩ : ∃ k : Vote, g ≠ k ∧ h ≠ k := by
    fin_cases g <;> fin_cases h <;> decide
  have hs := mixed_permute L L g h g (Equiv.swap g h)
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,mixed_swap L h g h] at hs
  have ht := mixed_total L L g h
  rw [vote_set g h k hgh hgk hhk,sum_insert (by simp [hgh,hgk]),
    sum_insert (by simp [hhk]),sum_singleton,mixed_third L g h k hgh hgk hhk,hs] at ht
  linarith

lemma clean_law (L : ℕ) (g k : Vote) :
    (mixedWin L 0 g g k:ℝ) = response (gamma L) g k := by
  unfold response gamma
  split
  · rename_i h
    subst k
    rw [mixed_clean,add_zero]
    push_cast
    ring
  · rename_i h
    rw [mixed_clean_other _ _ _ _ (Ne.symm h),add_zero]
    push_cast
    ring

lemma pooled_law (L : ℕ) (g h k : Vote) :
    (mixedWin L L g h k:ℝ) = bothCall (gamma (2*L)) (thirdWin L) g h k := by
  by_cases e : g = h
  · subst h
    have he : mixedWin L L g g k = mixedWin (2*L) 0 g g k := by
      by_cases e' : g = k
      · subst k
        rw [mixed_clean,mixed_clean,two_mul,add_zero]
      rw [mixed_clean_other _ _ _ _ e',mixed_clean_other _ _ _ _ e',two_mul,add_zero]
    rw [he,clean_law,bothCall,ite_eq_left rfl]
  rw [bothCall,ite_eq_right e]
  split
  · rename_i h'
    rcases h' with rfl|rfl
    · rw [mixed_first _ _ _ e]; push_cast; rfl
    · rw [mixed_swap,mixed_first _ _ _ (Ne.symm e)]; push_cast; rfl
  rename_i h'
  exact congrArg _ (mixed_third L g h k e (fun hh => h' (.inl hh.symm))
    (fun hh => h' (.inr hh.symm)))

end WindowPoolingProof
