module
public import FragmentRates.Emission
@[expose] public noncomputable section
namespace FragmentRates
open Polynomial Finset

theorem eval_length (B : Poly) (A : ℕ → Poly) (z : ℝ) (hz : B.eval z ≠ 0)
    (l : List Block) :
    (lengths A l).eval z = (B.eval z)^l.length * normalizedLength B A z l := by
  induction l with
  | nil => simp [lengths,normalizedLength]
  | cons b l ih =>
    rw [lengths,eval_mul,normalizedLength,List.length_cons,ih,pow_succ]
    field_simp

theorem eval_mark (B : Poly) (A : ℕ → Poly) (z w : ℝ) (hz : B.eval z ≠ 0)
    (hw : B.eval w ≠ 0) (l : List Block) :
    B.eval z * B.eval w * (slice z (marks B A l)).eval w =
      (B.eval z * B.eval w)^l.length * normalizedMark B A z w l := by
  induction l with
  | nil => simp [marks,normalizedMark,slice]
  | cons b l ih =>
    have e : slice z (marks B A (b::l)) =
        C (B.eval z) * A b.last * slice z (marks B A l) +
          C ((lengths A l).eval z) * B^l.length * slice z (letters b) := by
      have f := slice_lift z B
      have g := slice_lift z (A b.last)
      unfold slice at f g ⊢
      simp [marks,f,g]
    rw [e,eval_add,eval_mul,eval_mul,eval_C,eval_mul,eval_mul,eval_C,eval_pow,
      eval_length B A z hz,normalizedMark,List.length_cons,pow_succ]
    have h := congrArg (fun x => (A b.last).eval w * x) ih
    simp only [mul_pow] at h ⊢
    field_simp
    linear_combination h

theorem observed (r k a s : ℝ) (hr : 0 ≤ r) (tr : r < 1) (hk : 0 < k)
    (tk : k < 1) (hs : 0 < s) (ha : 0 ≤ 1-s-a) (pa : 0 < a) (l u : List Block)
    (S : Set ℝ) (inf : S.Infinite) (reg : ∀ z ∈ S, (denom r k).eval z ≠ 0)
    (empty : (1-k)*a^l.length = (1-k)*a^u.length)
    (len : ∀ z ∈ S, normalizedLength (denom r k) (kernel r k a s) z l =
      normalizedLength (denom r k) (kernel r k a s) z u)
    (mark : ∀ z ∈ S, ∀ w ∈ S, normalizedMark (denom r k) (kernel r k a s) z w l =
      normalizedMark (denom r k) (kernel r k a s) z w u) : l = u := by
  have n := (pow_right_strictAnti₀ pa (by linarith : a < 1)).injective
    (mul_left_cancel₀ (sub_pos.mpr tk).ne' empty)
  apply ancestral r k a s hr tr hk tk hs ha pa l u empty
  · apply Polynomial.eq_of_infinite_eval_eq
    apply inf.mono
    intro z hz
    simp only [Set.mem_ofPred_eq,eval_length _ _ z (reg z hz),n,len z hz]
  have h (z : ℝ) (hz : z ∈ S) :
      slice z (marks (denom r k) (kernel r k a s) l) =
        slice z (marks (denom r k) (kernel r k a s) u) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply inf.mono
    intro w hw
    rw [Set.mem_ofPred_eq]
    apply mul_left_cancel₀ (mul_ne_zero (reg z hz) (reg w hw))
    rw [eval_mark _ _ z w (reg z hz) (reg w hw),eval_mark _ _ z w (reg z hz) (reg w hw),
      n,mark z hz w hw]
  ext i : 2
  apply Polynomial.eq_of_infinite_eval_eq
  apply inf.mono
  intro z hz
  simpa [slice,coeff_map] using congrArg (fun p : Poly => p.coeff i) (h z hz)

end FragmentRates
