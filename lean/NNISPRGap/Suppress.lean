module

public import NNISPRGap.Convolution

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

private theorem collapse_update {E : Type} {B : Finset E} {i j : E}
    (hi : i ∉ B) (hj : j ∈ B) (z : E → Letter) (u v : Letter) :
    zeroOn B (joinAt i j (Function.update (Function.update z i u) j v)) =
      zeroOn B (Function.update z i (u + v)) := by
  have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
  funext e
  by_cases he : e ∈ B
  · simp [zeroOn, he]
  have hej : e ≠ j := fun h => he (h.symm ▸ hj)
  by_cases hei : e = i
  · subst e
    simp [zeroOn, joinAt, hi, hij]
  · simp [zeroOn, joinAt, he, hei, hej]

/-- **Equation 8** (`eq:projection`). Marginalization by merging the increments on an exposed path. -/
theorem collapse_site {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {B : Finset E} {i j : E} (hi : i ∉ B) (hj : j ∈ B) (g : Report E X) (x : X) :
    site (fun z => g (zeroOn B (joinAt i j z))) a x =
      site (g ∘ zeroOn B) (suppress i j a) x := by
  let h (z : E → Letter) : ℝ := if g (zeroOn B z) = x then 1 else 0
  let F (z : E → Letter) := h (joinAt i j z)
  let G (z : E → Letter) := ∑ v, change (a j) v * F (Function.update z j v)
  have pair (z : E → Letter) :
      (∑ u, change (a i) u * G (Function.update z i u)) =
        ∑ t, change (merged (a i) (a j)) t * h (Function.update z i t) := by
    rw [← sum_increments (a i) (a j) (fun t => h (Function.update z i t))]
    simp only [G, F, h, collapse_update hi hj]
  calc
    _ = ∑ z, massAt a z * F z := by simp [site, F, h, mul_ite]
    _ = ∑ z, massAt a z * G z := (resample ha j F).symm
    _ = ∑ z, massAt a z * ∑ u, change (a i) u * G (Function.update z i u) :=
      (resample ha i G).symm
    _ = ∑ z, massAt (suppress i j a) z * h z := by
      simp_rw [pair]
      exact change_edge ha i _ h
    _ = _ := by simp [site, h, mul_ite]

end NNISPRGap
