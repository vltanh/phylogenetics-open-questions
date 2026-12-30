import ReversibleGradME.Recovery
import ReversibleGradME.LocalDerivative
import ReversibleGradME.Adjoint

noncomputable section
open scoped BigOperators

namespace ReversibleGradME

theorem reverse_pairing (c : ℝ) (k : ℕ) (p h : Params k)
    (hp : Reversible k p) (Z : Mat (Ix k)) :
    mdot Z (tangent c k p h) =
      ppair k (reverse k p (eval c k p) Z) h := by
  induction k with
  | zero => simp [tangent, mdot, ppair]
  | succ k ih =>
      change Params k × (Ix k → ℝ) at p h
      change Mat (Option (Ix k)) at Z
      have recov := unstage_stage p.2 (eval c k p.1) hp.2
      change mdot Z (dstage p.2 (eval c k p.1) h.2
          (tangent c k p.1 h.1)) = _
      rw [stage_adjoint_identity]
      rw [ih p.1 h.1 hp.1 (pullState p.2 Z)]
      simp only [reverse, eval, recov, ppair]

theorem eval_curve_derivative (c : ℝ) (k : ℕ) (P : ℝ → Params k)
    (h : Params k) (t : ℝ) (hP : CurveDeriv k P h t) :
    ∀ i j, HasDerivAt (fun s => eval c k (P s) i j)
      (tangent c k (P t) h i j) t := by
  induction k with
  | zero =>
      intro i j
      exact hasDerivAt_const t (if i = j then 0 else c)
  | succ k ih =>
      exact stage_derivative (fun s => (P s).2)
        (fun s => eval c k (P s).1) h.2
        (tangent c k (P t).1 h.1) t hP.2
        (ih (fun s => (P s).1) h.1 hP.1)

theorem objective_curve_derivative (c : ℝ) (k : ℕ) (D : Mat (Ix k))
    (P : ℝ → Params k) (h : Params k) (t : ℝ)
    (hP : CurveDeriv k P h t) (hp : Reversible k (P t)) :
    HasDerivAt (fun s => objective c k D (P s))
      (ppair k (reverse k (P t) (eval c k (P t)) D) h) t := by
  have he := eval_curve_derivative c k P h t hP
  have hd : HasDerivAt (fun s => mdot D (eval c k (P s)))
      (mdot D (tangent c k (P t) h)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (he i j).const_mul (D i j)
  rw [reverse_pairing c k (P t) h hp D] at hd
  exact hd

theorem affine_zero (k : ℕ) (p h : Params k) : affine k p h 0 = p := by
  induction k with
  | zero => cases p; rfl
  | succ k ih =>
      apply Prod.ext
      · exact ih p.1 h.1
      · funext i; simp [affine]

theorem affine_curve_derivative (k : ℕ) (p h : Params k) (t : ℝ) :
    CurveDeriv k (affine k p h) h t := by
  induction k with
  | zero => trivial
  | succ k ih =>
      refine ⟨ih p.1 h.1, ?_⟩
      intro i
      change HasDerivAt (fun s : ℝ => p.2 i + s * h.2 i) (h.2 i) t
      exact (hasDerivAt_mul_const (x := t) (h.2 i)).const_add (p.2 i)

theorem full_directional_derivative (c : ℝ) (k : ℕ) (D : Mat (Ix k))
    (p h : Params k) (hp : Reversible k p) :
    HasDerivAt (fun t => objective c k D (affine k p h t))
      (ppair k (reverse k p (eval c k p) D) h) 0 := by
  have hd := objective_curve_derivative c k D (affine k p h) h 0
    (affine_curve_derivative k p h 0)
    (by simpa only [affine_zero] using hp)
  simpa only [affine_zero] using hd

private theorem ppair_zero (k : ℕ) (g : Params k) : ppair k g (pzero k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ppair, pzero, vdot, ih]

theorem ppair_basis (k : ℕ) (g : Params k) (z : Coord k) :
    ppair k g (basis k z) = component k g z := by
  induction k with
  | zero => exact Empty.elim z
  | succ k ih =>
      cases z with
      | inl z => simp [basis, ppair, component, vdot, ih]
      | inr i => simp [basis, ppair, component, vdot, ppair_zero]

theorem full_gradient (c : ℝ) (k : ℕ) (D : Mat (Ix k))
    (p : Params k) (hp : Valid k p) (z : Coord k) :
    HasDerivAt (fun t => objective c k D (affine k p (basis k z) t))
      (component k (reverse k p (eval c k p) D) z) 0 := by
  simpa only [ppair_basis] using full_directional_derivative c k D p
    (basis k z) (valid_reversible k p hp)

end ReversibleGradME
