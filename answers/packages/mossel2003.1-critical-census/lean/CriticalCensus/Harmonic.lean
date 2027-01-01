module

public import CriticalCensus.Mixing

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem real_fixed_constant {q : ℕ} {M : Channel q}
    (hM : Stochastic M) (hp : IrreducibleChannel M)
    {x : Vec q} (hx : M.mulVec x = x) (i j : Fin q) : x i = x j := by
  have hpow (n : ℕ) : (M ^ n).mulVec x = x := by
    induction n with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hx, ih]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hmax (a : Fin q) : x a = x k := by
    obtain ⟨n, hn⟩ := hp k a
    have hs : Stochastic (M ^ n) := Matrix.mem_rowStochastic_iff_sum.mp
      (pow_mem (Matrix.mem_rowStochastic_iff_sum.mpr hM) n)
    have he : ∑ l, (M ^ n) k l * x l = ∑ l, (M ^ n) k l * x k := by
      rw [← Finset.sum_mul, hs.2, one_mul]
      exact congrFun (hpow n) k
    apply mul_left_cancel₀ hn.ne'
    exact (Finset.sum_eq_sum_iff_of_le fun l hl =>
      mul_le_mul_of_nonneg_left (hk l hl) (hs.1 k l)).mp he a (Finset.mem_univ a)
  exact (hmax i).trans (hmax j).symm

theorem fixed_constant {q : ℕ} {M : Channel q} {π : Vec q}
    (hM : Stochastic M) (hp : IrreducibleChannel M) (hπ : Stationary M π)
    {x : Fin q → ℂ} (hx : (M.map Complex.ofReal).mulVec x = x) :
    x = fun _ => dotProduct (fun i => (π i : ℂ)) x := by
  have hre : M.mulVec (fun i => (x i).re) = fun i => (x i).re := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using congrArg Complex.re (congrFun hx i)
  have him : M.mulVec (fun i => (x i).im) = fun i => (x i).im := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using congrArg Complex.im (congrFun hx i)
  funext i
  have hc : x = fun _ => x i := funext fun j => Complex.ext
    (real_fixed_constant hM hp hre j i) (real_fixed_constant hM hp him j i)
  rw [hc, dotProduct, ← Finset.sum_mul, ← Complex.ofReal_sum, hπ.2.1, Complex.ofReal_one, one_mul]

end CriticalCensus
