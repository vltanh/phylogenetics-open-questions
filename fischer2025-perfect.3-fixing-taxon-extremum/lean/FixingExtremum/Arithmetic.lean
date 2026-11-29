module

public import FixingExtremum.Base

@[expose] public section

namespace FixingExtremum

/-- The product of positive block sizes dominates one plus their total excess. -/
theorem sum_excess_succ_le_prod {ι : Type*} (I : Finset ι) (b : ι → ℕ)
    (pos : ∀ i ∈ I, 0 < b i) :
    (∑ i ∈ I, (b i - 1)) + 1 ≤ ∏ i ∈ I, b i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have bi := pos i (by simp)
    have prev := ih (fun j h => pos j (Finset.mem_insert_of_mem h))
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    obtain ⟨d, hd⟩ : ∃ d, b i = d + 1 := ⟨b i - 1, by omega⟩
    rw [hd]
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    have hprod : 1 ≤ ∏ x ∈ I, b x := by omega
    have hd' : d ≤ d * ∏ x ∈ I, b x := by simpa using Nat.mul_le_mul_left d hprod
    omega

private theorem prod_small_blocks {ι : Type*} (I : Finset ι) (b : ι → ℕ)
    (pos : ∀ i ∈ I, 0 < b i) (le : ∀ i ∈ I, b i ≤ 2) :
    (∏ i ∈ I, b i) = 2 ^ (∑ i ∈ I, (b i - 1)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have bi := pos i (by simp)
    have bi' := le i (by simp)
    have prev := ih (fun j h => pos j (Finset.mem_insert_of_mem h))
      (fun j h => le j (Finset.mem_insert_of_mem h))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, prev, pow_add]
    rcases (show b i = 1 ∨ b i = 2 by omega) with h | h <;> simp [h]

private theorem two_pow_excess (e : ℕ) (he : 2 ≤ e) : 3*e+2 ≤ 2 * 2^e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [pow_succ]
    have : 4 ≤ 2^e := by
      calc
        4 = 2^2 := rfl
        _ ≤ 2^e := Nat.pow_le_pow_right (by decide) he
    omega

/-- For unequal profiles the counting estimate suffices except when both
the largest block and the product of the other block sizes are two. -/
theorem mixed_arithmetic {ι : Type*} (I : Finset ι) (b : ι → ℕ) {a : ℕ}
    (ha : 2 ≤ a) (pos : ∀ i ∈ I, 0 < b i) (largest : ∀ i ∈ I, b i ≤ a) :
    3 * (a + ∑ i ∈ I, (b i - 1)) ≤ a * ((∏ i ∈ I, b i) + 1) + (a - 1) + 1 ∨
    (a = 2 ∧ (∑ i ∈ I, (b i - 1)) = 1 ∧ (∏ i ∈ I, b i) = 2) := by
  let e := ∑ i ∈ I, (b i - 1)
  let p := ∏ i ∈ I, b i
  change 3 * (a + e) ≤ a * (p+1) + (a-1) + 1 ∨ (a=2 ∧ e=1 ∧ p=2)
  have hp : e+1 ≤ p := sum_excess_succ_le_prod I b pos
  have ha' : a - 1 + 1 = a := by omega
  by_cases big : 3 ≤ a
  · left
    nlinarith [Nat.mul_le_mul_left a hp, Nat.mul_le_mul_right e big]
  have two : a = 2 := by omega
  have hp' : p = 2^e := prod_small_blocks I b pos (fun i hi => two ▸ largest i hi)
  subst a
  rcases e with _ | (_ | e)
  · left; omega
  · right; simp_all
  · left
    have h := two_pow_excess (e+2) (by omega)
    change 3 * (2 + (e+2)) ≤ 2*(p+1)+(2-1)+1
    change p = 2^(e+2) at hp'
    omega

theorem sum_card_eq_parts_add_excess {α : Type*} (P : Finset (Finset α))
    (pos : ∀ B ∈ P, B.Nonempty) :
    (∑ B ∈ P, B.card) = P.card + ∑ B ∈ P, (B.card-1) := by
  have h : (∑ B ∈ P, B.card) = ∑ B ∈ P, (1 + (B.card - 1)) :=
    Finset.sum_congr rfl (fun B hB => by have := Finset.card_pos.mpr (pos B hB); omega)
  simpa [Finset.sum_add_distrib] using h

end FixingExtremum
