module

public import Discordance.TripletDefs
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Discordance.Proof

def denom (c d : ℝ) : ℝ[X] := (X+C c)*(X+C d)
def numer (c d a u v : ℝ) : ℝ[X] :=
  C u * denom c d + C (c*v/3) * (C 2 * (X+C d) - C (3*a))

lemma denom_degree (c d : ℝ) : (denom c d).natDegree ≤ 2 := by
  unfold denom
  exact natDegree_mul_le.trans (by simp)

lemma numer_degree (c d a u v : ℝ) : (numer c d a u v).natDegree ≤ 2 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (denom_degree _ _)
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C]; decide)

lemma rational_curve (c a b u v s : ℝ) (hc : 0 < c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 < s) :
    eval s (numer c (c+a+b) a u v) =
      tripletCurve c a b u v s * eval s (denom c (c+a+b)) := by
  simp [numer, denom, tripletCurve]
  field_simp

lemma pair_identity {I : Type*} [Fintype I]
    (c a b u v c' a' b' u' v' : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc' : 0 < c') (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hn : 5 ≤ Fintype.card I)
    (h : ∀ i, tripletCurve c a b u v (s i) = tripletCurve c' a' b' u' v' (s i)) :
    numer c (c+a+b) a u v * denom c' (c'+a'+b') =
      numer c' (c'+a'+b') a' u' v' * denom c (c+a+b) := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ hi (fun i => ?_) ?_
  · rw [eval_mul, eval_mul, rational_curve _ _ _ _ _ _ hc ha hb (hs i),
      rational_curve _ _ _ _ _ _ hc' ha' hb' (hs i), h]
    ring
  · refine lt_of_lt_of_le (max_lt ?_ ?_) hn
    all_goals exact lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add (numer_degree _ _ _ _ _) (denom_degree _ _))) (by decide)

lemma match_pole {c d a u v c' d' a' u' v' : ℝ}
    (h : numer c d a u v * denom c' d' = numer c' d' a' u' v' * denom c d)
    (r : ℝ) (hd : eval (-r) (denom c d) = 0) (hn : eval (-r) (numer c d a u v) ≠ 0) :
    r = c' ∨ r = d' := by
  have he := congrArg (eval (-r)) h
  rw [eval_mul, eval_mul, hd, mul_zero] at he
  have hz := (mul_eq_zero.mp he).resolve_left hn
  simp [denom] at hz
  rcases hz with e | e
  · left; linarith
  · right; linarith

end Discordance.Proof
