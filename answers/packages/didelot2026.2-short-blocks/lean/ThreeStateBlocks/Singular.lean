module

public import ThreeStateBlocks.Moments
public import ThreeStateBlocks.ForkRank

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

lemma binaryFrame (b u v x t : K) (hn : u+v ≠ 0) :
    (reducedP b u v).mulVec (doubleFrame u v x t) = doubleFrame u v x ((1-b)*t) ∧
    (∑ i, reducedStart u v i * doubleFrame u v x t i) = x := by
  constructor
  · funext i
    fin_cases i <;> simp [reducedP, binary, doubleFrame, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> field_simp <;> ring
  · simp [reducedStart, doubleFrame, Fin.sum_univ_two]
    field_simp
    ring

lemma binaryProduct (u v m x t : K) :
    (fun i => testRow ![m-u,m+v] (some m) i * doubleFrame u v x t i) =
      doubleFrame u v (u*v*t) (x+(v-u)*t) := by
  funext i
  fin_cases i <;> simp [testRow, doubleFrame] <;> ring

lemma binaryInitial (b u v : K) (hn : u+v ≠ 0) (hb : b ≠ 0) :
    startTwo (b*u/(u+v)) (b*v/(u+v)) = reducedStart u v := by
  have e : b*u/(u+v) + b*v/(u+v) = b := by
    rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ hn]
  funext i
  fin_cases i <;> simp [startTwo, reducedStart, e] <;> field_simp

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma combineForecast (z : Params K) (hz : z.interior) (h : z.alpha = 0)
    (u v : K) (hn : u+v ≠ 0) (hu : u*v = z.B) (hv : v-u = z.psi)
    (bs : List Bool) :
    let xs := bs.map fun b => if b then some z.mu else none
    ∃ x y t : K, forecast z.P z.p xs = z.frame x y t ∧
      forecast (reducedP z.b u v) ![z.mu-u,z.mu+v] xs = doubleFrame u v x t := by
  induction bs with
  | nil =>
    refine ⟨1,0,0,emptyForecast z,?_⟩
    funext i
    fin_cases i <;> simp [forecast, doubleFrame]
  | cons b bs ih =>
    obtain ⟨x,y,t,hf,hg⟩ := ih
    cases b
    · refine ⟨x,z.alpha*y,z.beta*t,skippedForecast z hz _ _ _ _ hf,?_⟩
      simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, forecast, testRow, one_mul, hg]
      exact (binaryFrame z.b u v x t hn).1
    · refine ⟨z.B*(z.beta*t),z.d*x-z.v*(z.beta*t),x+z.psi*(z.beta*t),?_,?_⟩
      · simpa [h] using centeredForecast z hz _ _ _ _ hf 0
      · simp only [List.map_cons, ↓reduceIte, forecast, hg, (binaryFrame z.b u v x t hn).1]
        rw [binaryProduct, hu, hv]
        rfl

/-- `thm:order` At a singular transition the constant and satellite coordinates give an exact binary law. -/
theorem singularProjection (z : Params K) (hz : z.interior) (h : z.alpha = 0)
    (u v : K) (hn : u+v ≠ 0) (hu : u*v = z.B) (hv : v-u = z.psi) (ys : List Bool) :
    z.law ys = prob (startTwo (z.b*u/(u+v)) (z.b*v/(u+v)))
      (reducedP z.b u v) ![z.mu-u,z.mu+v] ys := by
  rw [binaryInitial _ _ _ hn hz.2.2.1.ne']
  apply fromProbes z.pi z.P z.p _ _ _ z.mu
  intro bs _
  obtain ⟨x,y,t,hf,hg⟩ := combineForecast z hz h u v hn hu hv bs
  simp only [observe, hf, hg, (transitionFrame z hz _ _ _).2, (binaryFrame z.b u v x t hn).2]

end ThreeStateBlocks
