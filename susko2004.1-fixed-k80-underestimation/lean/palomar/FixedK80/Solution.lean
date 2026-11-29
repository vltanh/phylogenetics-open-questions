import FixedK80.Model

set_option autoImplicit false

namespace FixedK80Challenge
open FixedK80

theorem local_max_log_bracket {m B C s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s)
    (hB : 0 < B) (hC : 0 < C) (hmax : IsLocalMax (logLikelihood m B C) s) :
    min (-Real.log B) (-Real.log C/m) ≤ s ∧
    s ≤ max (-Real.log B) (-Real.log C/m) := by
  exact FixedK80.local_max_log_bracket hm hs hB hC hmax

theorem finite_laplace_lower {ι : Type*} [Fintype ι] (M : RateMixture ι) (a t : ℝ) :
    Real.exp (-a*t) ≤ laplace M a t := by
  exact FixedK80.finite_laplace_lower M a t

theorem mixture_score_negative {ι : Type*} [Fintype ι] (M : RateMixture ι)
    {m t s : ℝ} (hm : 1/2 ≤ m) (ht : 0 < t) (hst : t < s) :
    score m (slow s) (fast m s) (laplace M 1 t) (laplace M m t) < 0 := by
  exact FixedK80.mixture_score_negative M hm ht hst

theorem global_max_no_overestimate {ι : Type*} [Fintype ι] (M : RateMixture ι)
    {m t s : ℝ} (hm : 1/2 ≤ m) (ht : 0 < t)
    (hmax : ∀ x, 0 < x → mixtureLikelihood M m t x ≤ mixtureLikelihood M m t s) : s ≤ t := by
  exact FixedK80.global_max_no_overestimate M hm ht hmax

end FixedK80Challenge
