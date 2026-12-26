module

public import Mathlib.Tactic

@[expose] public section

namespace QuartetSharp

/-- Doubled score. Positive votes request a tie across signs; the two negative
votes on each same-sign pair contribute one exactly when its ranks differ. -/
def twiceScore {C : Type*} [Fintype C] (R B : ℤ) (p m : C → ℤ) : ℤ :=
  R * (R-1) + B * (B-1) +
    ∑ i, (2*p i*m i - p i*(p i-1) - m i*(m i-1))

/-- No summation over topologies is needed; the entire loss is a sum of squares. -/
theorem score_identity {C : Type*} [Fintype C] (R B : ℤ) (p m : C → ℤ)
    (hp : ∑ i, p i = R) (hm : ∑ i, m i = B) :
    twiceScore R B p m = R^2 + B^2 - ∑ i, (p i - m i)^2 := by
  have summand (i : C) : 2*p i*m i-p i*(p i-1)-m i*(m i-1) =
      p i + m i - (p i-m i)^2 := by ring
  simp only [twiceScore, summand, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hm]
  ring

theorem balanced_bound {C : Type*} [Fintype C] (r : ℤ) (p m : C → ℤ)
    (hp : ∑ i, p i = r) (hm : ∑ i, m i = r) :
    twiceScore r r p m ≤ 2*r^2 := by
  rw [score_identity r r p m hp hm]
  linarith [Finset.sum_nonneg (s := (Finset.univ : Finset C)) (fun i _ => sq_nonneg (p i-m i))]

theorem balanced_optimizers {C : Type*} [Fintype C] (r : ℤ) (p m : C → ℤ)
    (hp : ∑ i, p i = r) (hm : ∑ i, m i = r) :
    twiceScore r r p m = 2*r^2 ↔ ∀ i, p i = m i := by
  rw [score_identity r r p m hp hm]
  constructor
  · intro h
    have hz : ∑ i, (p i - m i)^2 = 0 := by linarith
    have hn := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset C)) => sq_nonneg (p i-m i))).mp hz
    intro i
    have hsq := hn i (Finset.mem_univ _)
    nlinarith [sq_eq_zero_iff.mp hsq]
  · intro h
    simp [h]
    ring

theorem balanced_attain (r : ℤ) :
    twiceScore r r (fun _ : Unit => r) (fun _ => r) = 2*r^2 := by
  simpa using (balanced_optimizers r (fun _ : Unit => r) (fun _ => r) (by simp) (by simp)).2
    (fun _ => rfl)

/-- For integral imbalances, summing the squares costs at least the absolute
value of the total imbalance. -/
theorem unbalanced_bound {C : Type*} [Fintype C] (R B : ℤ) (p m : C → ℤ)
    (hp : ∑ i, p i = R) (hm : ∑ i, m i = B) :
    twiceScore R B p m ≤ R^2+B^2-|R-B| := by
  rw [score_identity R B p m hp hm]
  have sums : ∑ i, (p i - m i) = R-B := by simp [Finset.sum_sub_distrib, hp, hm]
  have pos (x : ℤ) : x ≤ x^2 := by
    by_cases hx : x ≤ 0
    · linarith [sq_nonneg x]
    · have : 0 ≤ x-1 := by omega
      nlinarith [mul_nonneg (by omega : 0 ≤ x) this]
  have plus := Finset.sum_le_sum (s := (Finset.univ : Finset C))
    (fun i _ => pos (p i-m i))
  have minus := Finset.sum_le_sum (s := (Finset.univ : Finset C))
    (fun i _ => pos (-(p i-m i)))
  simp only [Finset.sum_neg_distrib, neg_sq, sums] at minus
  rw [sums] at plus
  have := abs_le.mpr (show -(∑ i, (p i-m i)^2) ≤ R-B ∧ R-B ≤ ∑ i, (p i-m i)^2 by omega)
  omega

/-- One balanced class and k singleton surplus classes attain the general bound
when red is the majority. Interchanging the two colours handles a blue majority. -/
theorem surplus_attain (b k : ℕ) :
    ∃ p m : Unit ⊕ Fin k → ℤ, (∑ i, p i) = b+k ∧ (∑ i, m i) = b ∧
      twiceScore (b+k) b p m = (b+k)^2+b^2-k := by
  let p : Unit ⊕ Fin k → ℤ := Sum.elim (fun _ => b) (fun _ => 1)
  let m : Unit ⊕ Fin k → ℤ := Sum.elim (fun _ => b) (fun _ => 0)
  have hp : ∑ i, p i = b+k := by simp [p, Fintype.sum_sum_type]
  have hm : ∑ i, m i = b := by simp [m, Fintype.sum_sum_type]
  refine ⟨p, m, hp, hm, ?_⟩
  rw [score_identity _ _ _ _ hp hm]
  simp [p, m, Fintype.sum_sum_type]

theorem twice_choose_two (n : ℕ) : 2*n.choose 2 + n = n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ.choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
      Nat.choose_one_right]
    nlinarith

/-- Choose three times j taxa of each sign and ask for 2j+1 agreements above average. -/
theorem quadratic_no (j : ℕ) (hj : 1 ≤ j) :
    let r := 3*j
    let votes := r*r + 4*(r.choose 2)
    let supports := (2*r).choose 2
    let k := 2*j+1
    3*r^2 < votes+3*k ∧ votes = 27*j^2-6*j ∧ supports = 18*j^2-3*j ∧ k^2 ≤ votes := by
  dsimp
  have h1 := twice_choose_two (3*j)
  have h2 := twice_choose_two (2*(3*j))
  have hh : j ≤ j^2 := by nlinarith [Nat.mul_le_mul_left j hj]
  have v : 3*j*(3*j) + 4*(3*j).choose 2 + 6*j = 27*j^2 := by nlinarith
  have b : (2*(3*j)).choose 2 + 3*j = 18*j^2 := by nlinarith
  exact ⟨by nlinarith, by omega, by omega, by nlinarith⟩

end QuartetSharp
