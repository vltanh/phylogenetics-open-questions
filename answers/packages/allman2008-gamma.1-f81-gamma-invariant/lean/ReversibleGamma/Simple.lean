module

public import ReversibleGamma.Spectra

@[expose] public noncomputable section

namespace ReversibleGamma

/-- A simple zero-cubic mode and a repeated complementary space.
The differences d, t, u correspond to no middle decay, simple decay and repeated decay. -/
theorem simple_separation {Ω I : Type*} [Fintype Ω] [Fintype I] [Nontrivial I]
    (π w : Ω → ℝ) (f : I → Ω → ℝ) (s b : I → ℝ) (d t u : ℝ)
    (hπ : ∀ x, 0 < π x) (hw : w ≠ 0)
    (norm : ∀ i, weight π (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → weight π (f i) (f j) = 0)
    (sq : ∀ x, w x ^ 2 = 1 + ∑ i, s i * f i x)
    (mult : ∀ i x, w x * f i x = s i * w x + b i * f i x)
    (hs : ∃ i, s i ≠ 0)
    (cross : ∀ i j, i ≠ j → u * weight π (f i * f j) (f i * f j) = 0)
    (pair : ∀ i j, d + b i * b j * t + u * weight π (rest w (f i) (b i))
      (rest w (f j) (b j)) = 0) :
    d = 0 ∧ u = 0 ∧ ∃ i j, i ≠ j ∧ f i * f j ≠ 0 := by
  sorry

end ReversibleGamma
