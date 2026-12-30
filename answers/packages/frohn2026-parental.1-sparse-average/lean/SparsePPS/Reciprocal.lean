module

public import SparsePPS.LawDefs
public import SparsePPS.Average

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

lemma scale_bin (k x : ℕ) (p : ℚ) :
    ((k : ℚ)+1)*p * (probability k p x / (x+1 : ℚ)) = probability (k+1) p (x+1) := by
  have h : ((k : ℚ)+1)*k.choose x = ((k+1).choose (x+1) : ℚ)*((x : ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k x
  unfold probability
  rw [Nat.add_sub_add_right, pow_succ]
  field_simp
  linear_combination (p*p^x*(1-p)^(k-x)) * h

lemma bin_total (k : ℕ) (p : ℚ) :
    ∑ x ∈ range (k+1), probability k p x = 1 := by
  unfold probability
  rw [← add_pow, add_sub_cancel, one_pow]

theorem reciprocal_law (P : FiniteLaw) (X : ℕ → ℕ) (k : ℕ) (p : ℚ)
    (hp : 0 < p) (hx : BinomialCount P X k p) :
    mean P (fun z => 1/((X z : ℚ)+1)) = (1-(1-p)^(k+1))/(((k : ℚ)+1)*p) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  have he : mean P (fun z => 1/((X z : ℚ)+1)) =
      ∑ x ∈ range (k+1), probability k p x / (x+1 : ℚ) := by
    unfold mean
    have hm : ∀ z ∈ P.support, X z ∈ range (k+1) :=
      fun z hz => mem_range.mpr (Nat.lt_succ_of_le (hx.1 z hz))
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun x h => ?_
    rw [← hx.2 x (Nat.le_of_lt_succ (mem_range.mp h)), sum_div]
    refine sum_congr rfl fun z hz => ?_
    simp only [(mem_filter.mp hz).2, ← mul_div_assoc, mul_one]
  rw [he, mul_sum]
  simp only [scale_bin]
  have ht := bin_total (k+1) p
  rw [sum_range_succ', show probability (k+1) p 0 = (1-p)^(k+1) by simp [probability]] at ht
  linarith

lemma relative_unit {i e : ℚ} (he : e ≤ i) (hi : i = 0 ∨ 1 ≤ i) :
    relative e i ≤ 1 := by
  rcases hi with hi|hi
  · simp [relative, hi]
  have hp : 0 < i := by linarith
  rwa [relative, ite_eq_right hp.ne', div_le_one hp]

lemma ratio_point {i e cap : ℚ} {x : ℕ} (hi : i = 0 ∨ 1 ≤ i) (h : (x : ℚ) ≤ i)
    (hcap : 0 ≤ cap) (hc : e ≤ cap) :
    relative e i ≤ (2*cap) * (1/((x : ℚ)+1)) := by
  rcases hi with hi|hi
  · rw [relative, ite_eq_left hi]
    positivity
  have hp : 0 < i := by linarith
  rw [relative, ite_eq_right hp.ne', ← mul_div_assoc, mul_one, div_le_div_iff₀ hp (by positivity)]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    (by nlinarith [mul_nonneg hcap (show 0 ≤ 2*i-((x : ℚ)+1) by linarith)])

theorem paired_bound (P : FiniteLaw) (X : ℕ → ℕ) (k : ℕ) (p n cap : ℚ)
    (i e : ℕ → ℚ) (hp : 0 < p) (hp' : p ≤ 1) (hn : 0 < n) (hcap : 0 ≤ cap)
    (hk : n ≤ 4*((k : ℚ)+1)) (hx : BinomialCount P X k p)
    (hs : ∀ z ∈ P.support, (i z = 0 ∨ 1 ≤ i z) ∧ (X z : ℚ) ≤ i z ∧ e z ≤ cap) :
    mean P (fun z => relative (e z) (i z)) ≤ 8*cap/p/n := by
  have he := P.mono (f := fun z => relative (e z) (i z))
    (g := fun z => 2*cap*(1/((X z : ℚ)+1))) (by
      intro z hz
      obtain ⟨h₁,h₂,h₃⟩ := hs z hz
      exact ratio_point h₁ h₂ hcap h₃)
  rw [P.scale, reciprocal_law P X k p hp hx] at he
  refine he.trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hp') (k+1))) (by positivity))
    (show 0 ≤ 2*cap by positivity)).trans ?_
  field_simp
  nlinarith

end SparsePPS
