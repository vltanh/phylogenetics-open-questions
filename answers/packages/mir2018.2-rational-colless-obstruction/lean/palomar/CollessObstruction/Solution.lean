import CollessObstruction.Main

/-! Complete proof drafts for exactly the independent Challenge statements. -/

namespace CollessObstructionChallenge

open CollessObstruction
open scoped NNRat

theorem natural_word_collision (f : ℕ → ℕ) :
    ∃ u v : List ℕ, Allowed u ∧ Allowed v ∧ u ≠ v ∧
      u.prod = blockProduct ^ repetitions f ∧
      v.prod = blockProduct ^ repetitions f ∧ wordWeight f u = wordWeight f v := by
  exact CollessObstruction.natural_word_collision f

theorem affine_word_identity (f : ℕ → ℝ) (g : ℕ → ℕ) (b c : ℝ)
    (hg : g 0 = 0)
    (hfg : ∀ k, (k = 2 ∨ k = 3 ∨ k = 4) →
      f k = b * ((k : ℝ) - 1) + c * g k)
    {w : List ℕ} (hw : Allowed w) :
    realWordWeight f w + b = (f 0 + b) * w.prod + c * wordWeight g w := by
  exact CollessObstruction.affine_word_identity f g b c hg hfg hw

theorem affine_obstruction (D : Dissimilarity) (f : ℕ → ℝ)
    (hD : ZeroOnConstants D) (hf : AffineCommensurable f) :
    ∃ T U : Tree, Valid T ∧ Valid U ∧ DegreeFour T ∧ DegreeFour U ∧
      FullySymmetric T ∧ FullySymmetric U ∧ ¬Iso T U ∧
      leaves T = leaves U ∧ fsize f T = fsize f U ∧
      Valid (join T U) ∧ DegreeFour (join T U) ∧
      index D f (join T U) = 0 ∧ ¬FullySymmetric (join T U) := by
  exact CollessObstruction.affine_obstruction D f hD hf

theorem affine_not_sound (D : Dissimilarity) (f : ℕ → ℝ)
    (hD : ZeroOnConstants D) (hf : AffineCommensurable f) : ¬Sound D f := by
  exact CollessObstruction.affine_not_sound D f hD hf

theorem natural_not_sound (D : Dissimilarity) (f : ℕ → ℕ)
    (hD : ZeroOnConstants D) : ¬Sound D (fun k => (f k : ℝ)) := by
  exact CollessObstruction.natural_not_sound D f hD

theorem rational_internal_not_sound (D : Dissimilarity) (f : ℕ → ℝ)
    (hD : ZeroOnConstants D) (q₂ q₃ q₄ : ℚ≥0)
    (h₂ : f 2 = q₂) (h₃ : f 3 = q₃) (h₄ : f 4 = q₄) : ¬Sound D f := by
  exact CollessObstruction.rational_internal_not_sound D f hD q₂ q₃ q₄ h₂ h₃ h₄

theorem rational_not_sound (D : Dissimilarity) (f : ℕ → ℚ≥0)
    (hD : ZeroOnConstants D) : ¬Sound D (fun k => (f k : ℝ)) := by
  exact CollessObstruction.rational_not_sound D f hD

end CollessObstructionChallenge
