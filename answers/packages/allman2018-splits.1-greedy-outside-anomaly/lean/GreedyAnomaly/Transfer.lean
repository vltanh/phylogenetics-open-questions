module

public import GreedyAnomaly.Defs

@[expose] public section
namespace GreedyAnomaly

theorem total_variation_tie {X : Type*} (U : Finset X) (m r : X)
    (hm : m ∈ U) (hr : r ∈ U) (hne : m ≠ r)
    (p : X → ℝ) (hp : ∀ x ∈ U, 0 ≤ p x) (ht : ∑ x ∈ U, p x = 1)
    (δ : ℝ) (hd : 0 < δ) (he : p r + δ = p m) :
    ∃ p' : X → ℝ, (∀ x ∈ U, 0 ≤ p' x) ∧ ∑ x ∈ U, p' x = 1 ∧ p' r = p' m ∧
      p' r - p r = δ / 2 ∧
      ∀ A : Finset X, A ⊆ U → |(∑ x ∈ A, p' x) - ∑ x ∈ A, p x| ≤ δ / 2 := by
  classical
  let p' (x : X) := p x + (if x = r then δ / 2 else 0) - (if x = m then δ / 2 else 0)
  have total (A : Finset X) :
      ∑ x ∈ A, p' x = ∑ x ∈ A, p x + (if r ∈ A then δ / 2 else 0) -
        (if m ∈ A then δ / 2 else 0) := by
    unfold p'
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' A r (fun _ => δ / 2), Finset.sum_ite_eq' A m (fun _ => δ / 2)]
  refine ⟨p', ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x = m
    · subst x
      simp only [p', hne, ↓reduceIte]
      linarith [hp r hr]
    · have : 0 ≤ (if x = r then δ / 2 else 0) := by split <;> positivity
      simp only [p', h, ite_false, sub_zero]
      exact add_nonneg (hp x hx) this
  · simp [total, ht, hm, hr]
  · simp only [p', hne, hne.symm, ↓reduceIte]
    linarith
  · simp only [p', hne.symm, ↓reduceIte]
    ring
  · intro A _
    rw [total, abs_le]
    split_ifs <;> constructor <;> linarith

theorem weighted_budget {ι : Type*} (s : Finset ι) (weight : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ weight i)
    (survive : ι → ℝ) (hs : ∀ i ∈ s, 0 ≤ survive i ∧ survive i ≤ 1)
    (h : ∀ i ∈ s, 1 - survive i ≤ weight i) :
    1 - ∏ i ∈ s, survive i ≤ ∑ i ∈ s, weight i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s na ih =>
    have sub (i) (hi : i ∈ s) : i ∈ insert a s := Finset.mem_insert.mpr (Or.inr hi)
    have h0 := ih (fun i hi => hw i (sub i hi)) (fun i hi => hs i (sub i hi))
      (fun i hi => h i (sub i hi))
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := hs a (Finset.mem_insert_self a s)
    have h3 := Finset.sum_nonneg (s := s) (f := weight) (fun i hi => hw i (sub i hi))
    rw [Finset.prod_insert na, Finset.sum_insert na]
    nlinarith [mul_le_mul_of_nonneg_left h0 h2.1, mul_le_mul_of_nonneg_right h2.2 h3]

end GreedyAnomaly
