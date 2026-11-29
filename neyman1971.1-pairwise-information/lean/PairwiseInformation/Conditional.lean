import PairwiseInformation.Main
import Mathlib.Data.Finset.Union

noncomputable section

namespace PairwiseInformation

/-- Reconstruction from a pairwise summary and the all-equal count.
The final filter in `fibre` removes candidates with infeasible natural subtractions. -/
def reconstruct (s : Summary) (a : ℕ) : Counts :=
  ⟨a, s.n - s.d23 - a, s.n - s.d13 - a, s.n - s.d12 - a,
    s.d12 + s.d13 + s.d23 + 2 * a - 2 * s.n⟩

theorem reconstruct_summary (x : Counts) : reconstruct (summary x) x.a = x := by
  ext <;> simp only [reconstruct, summary] <;> omega

/-- Exact fibre enumeration using only n+1 candidates. -/
def fibre (s : Summary) : Finset Counts :=
  ((Finset.range (s.n + 1)).image (reconstruct s)).filter fun x => summary x = s

theorem mem_fibre (x : Counts) (s : Summary) : x ∈ fibre s ↔ summary x = s := by
  simp only [fibre, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨x.a, ?_, ?_⟩, h⟩
    · have hn := congrArg Summary.n h
      simp only [summary] at hn
      omega
    · rw [← h]
      exact reconstruct_summary x


def conditional (p : Weights) (s : Summary) (x : Counts) : ℝ :=
  mass p x / ∑ y ∈ fibre s, mass p y

/-- Unnormalized one-dimensional exponential-family weights within a fibre. -/
def tiltWeight (p : Weights) (anchor x : Counts) : ℝ :=
  multinomialCoefficient x * Real.exp (((x.a : ℝ) - anchor.a) * contrast p)

theorem multinomialCoefficient_pos (x : Counts) : 0 < multinomialCoefficient x := by
  unfold multinomialCoefficient
  positivity

theorem mass_pos {p : Weights} (hp : Positive p) (x : Counts) : 0 < mass p x :=
  mul_pos (multinomialCoefficient_pos x) (likelihood_pos hp x)

/-- Exact likelihood factorization on a fibre, without an asymptotic approximation. -/
theorem likelihood_fibre {p : Weights} (hp : Positive p)
    (anchor x : Counts) (h : summary anchor = summary x) :
    likelihood p x = likelihood p anchor *
      Real.exp (((x.a : ℝ) - anchor.a) * contrast p) := by
  have hf := logLikelihood_fibre p anchor x h
  have hlog : logLikelihood p x =
      logLikelihood p anchor + ((x.a : ℝ) - anchor.a) * contrast p := by linarith
  calc
    likelihood p x = Real.exp (logLikelihood p x) := by
      rw [← log_likelihood hp x, Real.exp_log (likelihood_pos hp x)]
    _ = Real.exp (logLikelihood p anchor + ((x.a : ℝ) - anchor.a) * contrast p) := by rw [hlog]
    _ = likelihood p anchor * Real.exp (((x.a : ℝ) - anchor.a) * contrast p) := by
      rw [Real.exp_add, ← log_likelihood hp anchor, Real.exp_log (likelihood_pos hp anchor)]

theorem mass_fibre {p : Weights} (hp : Positive p)
    (anchor x : Counts) (h : summary anchor = summary x) :
    mass p x = likelihood p anchor * tiltWeight p anchor x := by
  unfold mass tiltWeight
  rw [likelihood_fibre hp anchor x h]
  ring

/-- Exact conditional distribution: all parameter dependence is through one contrast. -/
theorem conditional_tilt {p : Weights} (hp : Positive p) (s : Summary)
    (anchor x : Counts) (ha : summary anchor = s) (hx : summary x = s) :
    conditional p s x =
      tiltWeight p anchor x / ∑ y ∈ fibre s, tiltWeight p anchor y := by
  have hn : mass p x = likelihood p anchor * tiltWeight p anchor x :=
    mass_fibre hp anchor x (ha.trans hx.symm)
  have hd : (∑ y ∈ fibre s, mass p y) =
      likelihood p anchor * ∑ y ∈ fibre s, tiltWeight p anchor y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    exact mass_fibre hp anchor y (ha.trans ((mem_fibre y s).mp hy).symm)
  unfold conditional
  rw [hn, hd, mul_div_mul_left _ _ (likelihood_pos hp anchor).ne']

end PairwiseInformation
