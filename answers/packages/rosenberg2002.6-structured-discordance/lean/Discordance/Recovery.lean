module

public import Discordance.Poles

@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Discordance.Proof

lemma ordered_poles {c d a u v c' d' a' u' v' : ℝ}
    (h : numer c d a u v * denom c' d' = numer c' d' a' u' v' * denom c d)
    (hc : 0 < c) (ha : 0 < a) (hd : c < d) (hd' : c' ≤ d') (hv : v ≠ 0)
    (hg : 2*(d-c) ≠ 3*a) : c = c' ∧ d = d' := by
  have h₀ : c = c' ∨ c = d' := by
    apply match_pole h _ (by simp [denom])
    simp only [numer, denom, eval_add, eval_mul, eval_sub, eval_X, eval_C, neg_add_cancel,
      zero_mul, mul_zero, zero_add]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hc.ne' hv) (by norm_num)) (by
      intro hz
      apply hg
      linarith)
  have h₁ : d = c' ∨ d = d' := by
    apply match_pole h _ (by simp [denom])
    simp only [numer, denom, eval_add, eval_mul, eval_sub, eval_X, eval_C, neg_add_cancel,
      mul_zero, zero_add, zero_sub]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hc.ne' hv) (by norm_num))
      (neg_ne_zero.mpr (by positivity))
  rcases h₀ with h | h <;> rcases h₁ with h' | h' <;> constructor <;> linarith

lemma resolve_numerator {c d a u v a' u' v' : ℝ}
    (hc : 0 < c) (hd : c < d) (hv : v ≠ 0)
    (he : numer c d a u v = numer c d a' u' v') : a = a' ∧ u = u' ∧ v = v' := by
  have heq (t : ℝ) := congrArg (eval t) he
  have he₁ := heq (-d)
  have he₂ := heq (-c)
  have he₃ := heq 0
  simp [numer, denom] at he₁ he₂ he₃
  have he₄ : c*v*a = c*v'*a' := by linarith only [he₁]
  have he₅ : v = v' := by
    apply mul_left_cancel₀ (show c*(d-c) ≠ 0 by have : 0 < d-c := sub_pos.mpr hd; positivity)
    linarith only [he₂, he₄]
  subst v'
  have he₆ : a = a' := mul_left_cancel₀ (mul_ne_zero hc.ne' hv) he₄
  subst a'
  refine ⟨rfl, ?_, rfl⟩
  apply mul_right_cancel₀ (show c*d ≠ 0 by have : 0 < d := hc.trans hd; positivity)
  linarith only [he₃]

/-- `thm:recovery` Five concordance frequencies identify the exchange and coalescence rates. -/
theorem triplet_recovery {I : Type*} [Fintype I]
    (c a b u v c' a' b' u' v' : ℝ) (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b)
    (hv : v ≠ 0) (hg : a ≠ 2*b)
    (hc' : 0 < c') (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hn : 5 ≤ Fintype.card I)
    (h : ∀ i, tripletCurve c a b u v (s i) = tripletCurve c' a' b' u' v' (s i)) :
    c = c' ∧ a = a' ∧ b = b' ∧ u = u' ∧ v = v' := by
  have hp := pair_identity _ _ _ _ _ _ _ _ _ _ hc ha.le hb hc' ha' hb' s hs hi hn h
  obtain ⟨hcc, hdd⟩ := ordered_poles hp hc ha (by linarith) (by linarith) hv
    (by intro hn; exact hg (by linarith))
  subst c'
  rw [← hdd] at hp
  have hne : denom c (c+a+b) ≠ 0 := by
    intro he
    have hz := congrArg (eval 0) he
    simp [denom] at hz
    rcases hz with h | h <;> linarith
  obtain ⟨haa, huu, hvv⟩ := resolve_numerator hc (show c < c+a+b by linarith) hv
    (mul_right_cancel₀ hne hp)
  exact ⟨rfl, haa, by linarith, huu, hvv⟩

end Discordance.Proof
