module
public import TraceSupport
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public noncomputable section
namespace NeighborGradient
open DecoderFibres.NJ

/-- Only the input labels need distinct hyperbolic positions. The auxiliary
labels used for joins acquire their rows from the ordinary NJ reduction. -/
def onLabels (s : Finset ℕ) (d : Table ℝ) : Table ℝ := fun i j=>
  if i∈s ∧ j∈s then d i j else 0

theorem labelled_embedding_deriv {m : ℕ} (s : Finset ℕ) (x : ℝ) (t : ℝ→ℕ→ℝ) (z : ℝ→ℕ→Fin m→ℝ)
    (dt : ℕ→ℝ) (dz : ℕ→Fin m→ℝ) (ht : ∀ i∈s,HasDerivAt (fun a=>t a i) (dt i) x)
    (hz : ∀ i∈s, ∀ k,HasDerivAt (fun a=>z a i k) (dz i k) x)
    (sep : ∀ i∈s,∀ j∈s,i≠j→1<gram (t x) (z x) i j) :
    TableDeriv (fun a=>onLabels s (distances (t a) (z a)))
      (onLabels s (distanceTangent (t x) dt (z x) dz)) x := by
  intro i j
  by_cases both : i∈s ∧ j∈s
  · simp only [onLabels,ite_eq_left both,distances,distanceTangent]
    split_ifs with same
    · exact hasDerivAt_const _ _
    · apply hyperbolic_distance_deriv (g:=fun a=>gram (t a) (z a) i j) _ (sep i both.1 j both.2 same)
      exact ((ht i both.1).mul (ht j both.2)).sub (HasDerivAt.fun_sum
        (fun k _=>(hz i both.1 k).mul (hz j both.2 k)))
  · simp only [onLabels,ite_eq_right both]; exact hasDerivAt_const _ _

/-- Ordinary NJ limb derivatives use the same trace on the velocity table. -/
theorem length_deriv (tr : List Pair) (live : List ℕ) (u : ℕ) (j : ℕ)
    (d : Curve) (v : Table ℝ) {x : ℝ} (hd : TableDeriv d v x) :
    HasDerivAt (fun t=>(lengths tr live u (d t)).getD j 0) ((lengths tr live u v).getD j 0) x := by
  induction tr generalizing live u j d v with
  | nil =>
    match live with
    | [a,b,c] =>
      cases j with
      | zero => exact last_deriv hd _ _ _
      | succ j => cases j with
        | zero => exact last_deriv hd _ _ _
        | succ j => cases j with
          | zero => exact last_deriv hd _ _ _
          | succ j => exact hasDerivAt_const _ _
    | [] | [_] | [_,_] | _::_::_::_::_ => exact hasDerivAt_const _ _
  | cons p tr ih =>
    cases j with
    | zero => exact limb_deriv hd _ _ _
    | succ j => cases j with
      | zero => exact limb_deriv hd _ _ _
      | succ j => exact ih _ _ _ _ _ (reduce_deriv hd _ _)

def edges {m : ℕ} (tr : List Pair) (live : List ℕ) (u : ℕ) (d : Table ℝ) : Fin m→ℝ := fun j=>(lengths tr live u d).getD j.val 0

/-- A differentiable trace likelihood can consume all raw edge lengths jointly. -/
theorem likelihood_deriv {m : ℕ} (tr live u) (d : Curve) (v : Table ℝ) {x : ℝ}
    (hd : TableDeriv d v x) (loss : (Fin m→ℝ)→ℝ) (dLoss : (Fin m→ℝ)→L[ℝ]ℝ)
    (smooth : HasFDerivAt loss dLoss (edges tr live u (d x))) :
    HasDerivAt (fun t=>loss (edges tr live u (d t))) (dLoss (edges tr live u v)) x :=
  smooth.comp_hasDerivAt x (hasDerivAt_pi.mpr (fun j=>length_deriv tr live u j.val d v hd))

/-- Exact log marginal-likelihood gradient for any positive differentiable
terminal likelihood and the complete finite trace distribution. -/
theorem marginal_log_deriv (β : ℝ) (reward : List Pair→ℝ→ℝ) (vr : List Pair→ℝ) (x : ℝ)
    (hr : ∀ t,HasDerivAt (reward t) (vr t) x) (k rev live u) (d : Curve) (v : Table ℝ)
    (hd : TableDeriv d v x) (positive : 0<walk β (fun t=>reward t x) k rev live u (d x)) :
    HasDerivAt (fun a=>Real.log (walk β (fun t=>reward t a) k rev live u (d a)))
      (sampleGradient β (fun t=>reward t x) vr k rev live u (d x) v 0 /
        walk β (fun t=>reward t x) k rev live u (d x)) x :=
  (sample_unbiased β reward vr x hr k rev live u d v hd).log positive.ne'

end NeighborGradient
