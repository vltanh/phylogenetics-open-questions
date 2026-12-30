module

public import StarMoments.LayerDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n : ℕ}

theorem omitted_pairs (B X : Subsets n) (h : X ⊆ B) :
    (∑ D ∈ B.powersetCard 2, column (B \ D) X) =
      ((B.card - X.card).choose 2 : ℝ) * column B X := by
  have hsum : (∑ D ∈ B.powersetCard 2, column (B \ D) X) =
      ∑ D ∈ B.powersetCard 2, if D ⊆ B \ X then column B X else 0 := by
    apply Finset.sum_congr rfl
    intro D hD
    obtain ⟨hd,hd2⟩ := Finset.mem_powersetCard.mp hD
    have he : X ⊆ B \ D ↔ D ⊆ B \ X := by
      constructor
      · exact fun ht j hj => Finset.mem_sdiff.mpr ⟨hd hj,
          fun hx => (Finset.mem_sdiff.mp (ht hx)).2 hj⟩
      · exact fun ht j hj => Finset.mem_sdiff.mpr ⟨h hj,
          fun hx => (Finset.mem_sdiff.mp (ht hx)).2 hj⟩
    have hh : (B \ D).card + 2 = B.card := by
      rw [Finset.card_sdiff_of_subset hd,← hd2,Nat.sub_add_cancel (Finset.card_le_card hd)]
    have hphase : phase (B \ D) = phase B := by
      unfold phase
      rw [← hh,pow_add]
      norm_num
    simp only [column,hphase,contains,he,ite_eq_left h,mul_one]
    split <;> ring
  have hw : (B.powersetCard 2).filter (fun D => D ⊆ B \ X) = (B \ X).powersetCard 2 := by
    ext D
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_,h1⟩,h2⟩ => ⟨h2,h1⟩,fun ⟨h1,h2⟩ =>
      ⟨⟨Finset.Subset.trans h1 Finset.sdiff_subset,h2⟩,h1⟩⟩
  rw [hsum,← Finset.sum_filter,hw,Finset.sum_const,Finset.card_powersetCard,
    Finset.card_sdiff_of_subset h,nsmul_eq_mul]

theorem jump_identity {q : Profile n} (hq : parityRows q) (B : Subsets n) (ho : ¬ Even B.card) :
    (∑ X, q X * (column B X - ∑ D ∈ B.powersetCard 2, column (B \ D) X)) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [show (∑ X, q X * column B X) = 0 from hq B ho, Finset.sum_comm]
  rw [Finset.sum_eq_zero,sub_zero]
  intro D hd
  obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp hd
  apply hq
  rw [Finset.card_sdiff_of_subset h1]
  have := Finset.card_le_card h1
  rw [Nat.even_iff] at ho ⊢
  omega

/-- `lem:jump` Subtracting the odd equations after pair deletion forces the remaining marked subset to have positive weight. -/
theorem force_step {q : Profile n} (h0 : ∀ X, 0 ≤ q X) (hq : parityRows q)
    {B Y : Subsets n} (ho : ¬ Even B.card)
    (hs : ∀ X ⊆ B, 0 < q X →
      X.card + 3 = B.card ∨ X.card + 2 = B.card ∨ X = Y)
    (hh : ∃ X ⊆ B, 0 < q X ∧ X.card + 3 = B.card) : 0 < q Y := by
  by_contra! hy
  let f := fun X => column B X - ∑ D ∈ B.powersetCard 2, column (B \ D) X
  have val (X) (hx : X ⊆ B) (hc : X.card + 3 = B.card) : f X = 2 := by
    have he : Even X.card := by rw [Nat.even_iff] at ho ⊢; omega
    have h3 : B.card - X.card = 3 := by omega
    unfold f
    rw [omitted_pairs B X hx,h3]
    simp only [column,phase,he.neg_one_pow,
      (Nat.not_even_iff_odd.mp ho).neg_one_pow,contains,ite_eq_left hx]
    norm_num [Nat.choose]
  have hf (X) (_ : X ∈ Finset.univ) : 0 ≤ q X * f X := by
    rcases (h0 X).eq_or_lt with e|e
    · rw [← e,zero_mul]
    by_cases hx : X ⊆ B
    · rcases hs X hx e with h|h|rfl
      · rw [val X hx h]; positivity
      · have h2 : B.card - X.card = 2 := by omega
        simp [f,omitted_pairs B X hx,h2]
      · exact (hy.not_gt e).elim
    · have hc (D : Subsets n) : column (B \ D) X = 0 := by
        have hd : ¬ X ⊆ B \ D := fun h => hx (Finset.Subset.trans h Finset.sdiff_subset)
        simp [column,contains,hd]
      simp only [f,hc,Finset.sum_const_zero,sub_zero]
      simp [column,contains,hx]
  obtain ⟨X,hX,hp,h3⟩ := hh
  have ht : 0 < q X * f X := by rw [val X hX h3]; positivity
  exact (Finset.sum_pos' hf ⟨X,Finset.mem_univ _,ht⟩).ne' (jump_identity hq B ho)

end StarMoments
