module

public import ThreeStateBlocks.Order
public import ThreeStateBlocks.ReducedDefs
public import ThreeStateBlocks.Stats

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

lemma reducedProbes (m b u v : K) (hn : u+v ≠ 0) (bs : List Bool) :
    observe (reducedStart u v) (reducedP b u v) ![m-u,m+v]
      (bs.map fun d => if d then some m else none) = (pairCoordinates b u v bs).1 := by
  have h : forecast (reducedP b u v) ![m-u,m+v]
      (bs.map fun d => if d then some m else none) =
      doubleFrame u v (pairCoordinates b u v bs).1 (pairCoordinates b u v bs).2 := by
    induction bs with
    | nil =>
      funext i
      fin_cases i <;> simp [forecast, pairCoordinates, doubleFrame]
    | cons d bs ih =>
      cases d
      · simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, forecast,
          ih, testRow, one_mul, pairCoordinates]
        exact (binaryFrame b u v _ _ hn).1
      · simp only [List.map_cons, ↓reduceIte, forecast, ih, pairCoordinates,
          (binaryFrame b u v _ _ hn).1, binaryProduct]
  unfold observe
  rw [h]
  exact (binaryFrame b u v _ _ hn).2

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- `thm:mimic` A binary law reproduces the three-symbol moments by matching a variance and a skew. -/
theorem reproduceTriple (z : Params K) (hz : z.interior)
    (b u v : K) (hn : u+v ≠ 0) (hb : b ≠ 0)
    (h1 : z.C 1 = u*v*(1-b)) (h2 : z.C 2 = u*v*(1-b)^2)
    (h3 : z.T 1 1 = u*v*(1-b)^2*(v-u))
    (ys : List Bool) (len : ys.length = 3) :
    z.law ys = prob (startTwo (b*u/(u+v)) (b*v/(u+v)))
      (reducedP b u v) ![z.mu-u,z.mu+v] ys := by
  rw [binaryInitial _ _ _ hn hb]
  apply fromProbes z.pi z.P z.p _ _ _ z.mu
  intro bs hl
  rw [len] at hl
  change z.probes _ = _
  rw [reducedProbes _ _ _ _ hn]
  obtain ⟨x, y, t, rfl⟩ : ∃ x y t, bs = [x,y,t] := by
    match bs with
    | [x,y,t] => exact ⟨x,y,t,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl
  cases x <;> cases y <;> cases t <;>
    simp [leading z hz, shortTrailing z, simplifyFour z hz, h1, h2, h3, pairCoordinates] <;>
      ring_nf
  simp

lemma piValues (z : Params K) (hz : z.interior) :
    z.pi = ![z.r,z.s*z.w,z.s*(1-z.w)] := by
  have hn := (add_pos hz.1 hz.2.2.1).ne'
  funext i
  fin_cases i <;> simp [Params.pi, start, Params.s, Params.r] <;> field_simp <;> ring

lemma frameInner (z : Params K) (hz : z.interior) (x y t a b c : K) :
    (∑ i, z.pi i * (z.frame x y t i * z.frame a b c i)) =
      x*a + z.r*z.s*y*b + z.B*t*c := by
  rw [piValues z hz]
  simp [Fin.sum_univ_three, Params.frame, Params.g, Params.h, Params.B, Params.s,
    Params.v, Params.m]
  ring

lemma projectedMoments (z : Params K) (hz : z.interior) :
    let f := z.frame 0 (z.alpha*z.d) z.beta
    (∑ i, z.pi i * f i) = 0 ∧ (∑ i, z.pi i * (f i)^2) = z.C 2 ∧
    (∑ i, z.pi i * (z.centered i*f i)) = z.C 1 ∧
    (∑ i, z.pi i * (z.centered i*(f i)^2)) = z.T 1 1 := by
  refine ⟨(transitionFrame z hz _ _ _).2,?_,?_,?_⟩
  · simp only [sq, frameInner z hz, Params.C, Params.A]
    ring
  · rw [centerFrame, frameInner z hz]
    unfold Params.C Params.A
    ring
  · simp only [sq, ← mul_assoc (z.centered _), congrFun (productFrame z _ _ _) _,
      frameInner z hz, Params.T, Params.c, Params.B, Params.A]
    ring

lemma quadraticMean (z : Params K) (hz : z.interior) (s c : K) :
    let f := z.frame 0 (z.alpha*z.d) z.beta
    (∑ i, z.pi i * ((s+z.centered i)*(s*f i-c)^2)) =
      s^2 * (s*z.C 2 + z.T 1 1) - 2*s*c*z.C 1 + s*c^2 := by
  obtain ⟨h0,h2,h1,h3⟩ := projectedMoments z hz
  have hn : ∑ i, z.pi i = 1 :=
    (stationaryFork z.a z.b z.w ⟨hz.1,hz.2.1⟩ ⟨hz.2.2.1,hz.2.2.2.1⟩ hz.2.2.2.2).2.1.2.1
  have hf : ∑ i, z.pi i * z.centered i = 0 := by rw [centerFrame, (transitionFrame z hz _ _ _).2]
  dsimp only
  simp only [Fin.sum_univ_three] at h0 h1 h2 h3 hn hf ⊢
  linear_combination s^2*s*h2 + s^2*h3 - 2*s*s*c*h0 - 2*s*c*h1 + s*c^2*hn + c^2*hf

end ThreeStateBlocks
