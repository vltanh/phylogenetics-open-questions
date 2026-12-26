module
public import YuleRates.Invariants
public import YuleRates.Forcing
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma acceleration (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun s => tieFlow (x s) (e s))
      ((3*e u-2)*tieFlow (x u) (e u) + (x u)^2*(2*r-e u)) u := by
  have hx := h.dx u hu
  have he := h.de u hu
  have H := (((((hasDerivAt_const u (1:ℝ)).sub (he.const_mul 4)).add
    ((he.pow 2).const_mul 3)).sub (hx.pow 2)).div_const 2)
  convert H using 1 <;> simp [tieFlow, biasFlow] <;> ring

lemma tie_increases (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ)
    (h : Trajectory r x e) (u : ℝ) (hu : 0 < u) : 0 < tieFlow (x u) (e u) := by
  apply positive_forced_solution (fun t => 3*e t-2)
    (fun t => (x t)^2*(2*r-e t)) (fun t => tieFlow (x t) (e t))
    (fun t ht => by
      have he := (h.de t ht).continuousAt
      fun_prop)
    (fun t ht => by
      have hx := (h.dx t ht).continuousAt
      have he := (h.de t ht).continuousAt
      fun_prop)
    (fun t ht => acceleration r x e h t ht)
    (by simp [h.x0,h.e0,tieFlow]) (fun t ht => ?_) u hu
  obtain ⟨hx,_,he,_⟩ := trajectory_invariant r hr x e h t ht
  exact mul_pos (sq_pos_of_pos hx) (by linarith)

lemma monotone_accuracy (r : ℝ) (hr : 0<r) (x e : ℝ → ℝ)
    (h : Trajectory r x e) :
    StrictAntiOn (fun u => accuracy (x u)) (Ici 0) ∧ StrictMonoOn e (Ici 0) := by
  have hp (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun s => accuracy (x s)) (biasFlow r (x u) (e u)/2) u := by
    simpa [accuracy] using (((hasDerivAt_const u (1:ℝ)).add (h.dx u hu)).div_const 2)
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · exact fun u hu => (hp u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hp u hu.le).deriv]
      have bounds := trajectory_invariant r hr x e h u hu.le
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [bounds.2.2.1]) bounds.1)
        (by norm_num)
  · apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun u hu => (h.de u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      simpa [(h.de u hu.le).deriv] using tie_increases r hr x e h u hu

end YuleRates
