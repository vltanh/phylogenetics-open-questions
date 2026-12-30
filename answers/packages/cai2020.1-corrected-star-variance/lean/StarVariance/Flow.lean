module

public import StarVariance.FlowDefs

set_option maxHeartbeats 1200000
@[expose] public section
namespace StarVariance

theorem unique_curve (q b : ℝ) (u f g : Curve)
    (hf : backward q b u f) (hg : backward q b u g) : f = g := by
  let h := (fun t : ℝ => Real.exp (q*t)) * (f-g)
  have hd (t : ℝ) : HasDerivAt h 0 t := by
    have he := ((hasDerivAt_id' t).const_mul q).exp
    refine (he.mul ((hf.2 t).sub (hg.2 t))).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  funext t
  have e := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) t 0
  simpa [h,hf.1,hg.1,Real.exp_ne_zero,sub_eq_zero] using e

lemma combine (l : List ForestPair) (g : ForestPair → Coeff) (t : ℝ) :
    (l.map (fun p => spectral (g p) t)).sum =
      ∑ i, (((l.map (fun p => g p i)).sum : ℚ) : ℝ) * Real.exp (-(i.val:ℝ) * t) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,Rat.cast_add,add_mul,Finset.sum_add_distrib]
    rfl

lemma solves (a b : List Shape) (k : ℕ) (h : duringCheck (k+1) a b = true) :
    backward (demeRate a b) (eventual 6 (a++b))
      (fun t => ((demeNext a b).map (fun p => spectral (during k p.1 p.2) t)).sum)
      (spectral (during (k+1) a b)) := by
  rw [duringCheck, Bool.and_eq_true,decide_eq_true_eq] at h
  let c := during (k+1) a b
  constructor
  · rw [← h.1.1]
    simp [spectral]
  · intro t
    let F (i : Fin 16) (x : ℝ) := (c i : ℝ) * Real.exp (-(i.val:ℝ)*x)
    let D (i : Fin 16) := (c i : ℝ) * (Real.exp (-(i.val:ℝ)*t) * -(i.val:ℝ))
    have hd (i : Fin 16) : HasDerivAt (F i) (D i) t := by
      simpa [D,F] using (((hasDerivAt_id' t).const_mul (-(i.val:ℝ))).exp.const_mul (c i : ℝ))
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).congr_deriv ?_
    dsimp only
    rw [combine _ (fun p => during k p.1 p.2) t]
    unfold spectral
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← h.1.2.1 i]
    unfold D c
    push_cast
    ring

lemma delta_constant (r : ℚ) : spectral (deltaCoeff 0 r) = (fun _ => (r:ℝ)) := by
  funext t
  simp [spectral,deltaCoeff,Fin.sum_univ_succ]

theorem forest_solution (k : ℕ) (a b : List Shape) (f : Curve)
    (h : duringCheck k a b = true) : forestLaw k a b f ↔ f = spectral (during k a b) := by
  induction k generalizing a b f with
  | zero => rw [forestLaw,during,delta_constant]
  | succ k ih =>
    have H := solves a b k h
    rw [duringCheck,Bool.and_eq_true,List.all_eq_true] at h
    rw [forestLaw]
    constructor
    · rintro ⟨g,hg,e⟩
      have eq : (fun t => ((demeNext a b).map (fun p => g p t)).sum) =
          (fun t => ((demeNext a b).map (fun p => spectral (during k p.1 p.2) t)).sum) := by
        funext t
        congr 1
        exact List.map_congr_left fun p hp => by rw [(ih _ _ _ (h.2 p hp)).mp (hg p hp)]
      rw [eq] at e
      exact unique_curve _ _ _ _ _ e H
    · rintro rfl
      exact ⟨fun p => spectral (during k p.1 p.2),
        fun p hp => (ih _ _ _ (h.2 p hp)).mpr rfl, H⟩

end StarVariance
