module
public import GuideDuration.Mixture
public import GuideDuration.Modal

@[expose] public noncomputable section
namespace GuideDuration
open scoped BigOperators
open Choice

private lemma point (f : Law) (h : IsLaw f) (y : Choice) (opt : ∀ i, f i ≤ f y) :
    -3/10 ≤ (exampleLaw guide - exampleLaw y) ∧
    (1/5)*f worst - (3/10)*f guide - (4/5)*f best ≤ (exampleLaw guide - exampleLaw y) ∧
    (exampleLaw guide - exampleLaw y) ≤ 1/5 ∧ (exampleLaw guide - exampleLaw y) ≤ 1/5 + (2/5)*(f worst - f best) ∧
    (exampleLaw guide - exampleLaw y) ≤ (7/10)*f worst + (3/10)*f guide - (3/10)*f best := by
  have p := opt worst
  have q := opt guide
  have r := opt best
  have a := h.1 worst
  have b := h.1 guide
  have c := h.1 best
  have t := h.2
  rw [num] at t
  cases y <;> simp only [exampleLaw] <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem sharp_envelope {I : Type} [Fintype I] (q : ℚ) (m : I → ℚ)
    (f : I → Law) (win : I → Choice) (fit : Mix q m f win) :
    leastRisk q ≤ excess m win ∧ excess m win ≤ mostRisk q := by
  obtain ⟨pos,total,h,modal,avg⟩ := fit
  have t := fun i => point (f i) (h i) (win i) (modal i)
  have collect {u v : I → ℚ} (d : ∀ i, u i ≤ v i) :
      ∑ i, m i * u i ≤ ∑ i, m i * v i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (d i) (pos i)
  have lin (a b c d : ℚ) :
      ∑ i, m i * (a + b * f i worst + c * f i guide + d * f i best) =
        a + b * meanVisit q worst + c * meanVisit q guide + d * meanVisit q best := by
    simp only [mul_add,Finset.sum_add_distrib]
    have each (x : Choice) (k : ℚ) :
        ∑ i, m i * (k * f i x) = k * meanVisit q x := by
      rw [← avg x,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [each,each,each,← Finset.sum_mul,total,one_mul]
  unfold leastRisk mostRisk excess
  refine ⟨max_le ?_ ?_,le_min ?_ (le_min ?_ ?_)⟩
  · simpa only [← Finset.sum_mul,total,one_mul] using collect (fun i => (t i).1)
  · rw [show -11/20 + 3/4*q =
          ∑ i, m i * (0 + 1/5 * f i worst + (-3/10) * f i guide + (-4/5) * f i best) by
          rw [lin]; unfold meanVisit; ring]
    exact collect (fun i => by linarith only [(t i).2.1])
  · simpa only [← Finset.sum_mul,total,one_mul] using collect (fun i => (t i).2.2.1)
  · rw [show 3/5*q =
          ∑ i, m i * (1/5 + 2/5 * f i worst + 0 * f i guide + (-2/5) * f i best) by
          rw [lin]; unfold meanVisit; ring]
    exact collect (fun i => by linarith only [(t i).2.2.2.1])
  · rw [show -1/50 + 18/25*q =
          ∑ i, m i * (0 + 7/10 * f i worst + 3/10 * f i guide + (-3/10) * f i best) by
          rw [lin]; unfold meanVisit; ring]
    exact collect (fun i => by linarith only [(t i).2.2.2.2])

end GuideDuration
