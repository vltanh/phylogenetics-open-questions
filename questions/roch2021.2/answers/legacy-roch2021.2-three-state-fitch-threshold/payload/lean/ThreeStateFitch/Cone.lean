import ThreeStateFitch.Model

namespace ThreeStateFitch
noncomputable section

lemma physical_bounds {m : Message} (h : physical m) :
    0 ≤ x m ∧ 0 ≤ y m ∧ 0 ≤ z m ∧ x m+y m ≤ 1/3 ∧
    d m ≤ 3*x m ∧ e m ≤ 3*y m/2 := by
  rcases h with ⟨ha,hb,hc,hd,hz,hn⟩
  exact ⟨by linarith, by linarith, hz, by linarith, by linarith, by linarith⟩

lemma good_bounds {m : Message} (h : good m) :
    1/12 ≤ x m ∧ 0 ≤ y m ∧ 0 ≤ z m ∧ z m ≤ 1/4 ∧
    0 ≤ e m ∧ e m ≤ d m ∧ 0 ≤ d m ∧
    1/4 ≤ total m ∧ total m ≤ 1/3 ∧ 0 ≤ ratio m ∧ ratio m ≤ 2 := by
  have hp := physical_bounds h.1
  have hx : 1/12 ≤ x m := by linarith [h.2.2.2.1,h.2.2.2.2]
  have hx0 : 0 < x m := by linarith
  refine ⟨hx,hp.2.1,hp.2.2.1,?_,h.2.1,h.2.2.1,?_,h.2.2.2.2,hp.2.2.2.1,?_,?_⟩
  · linarith [h.1.2.2.2.2.2,h.2.2.2.2]
  · linarith [h.2.1,h.2.2.1]
  · exact div_nonneg hp.2.1 hx0.le
  · exact (div_le_iff₀ hx0).mpr (by simpa [ratio] using h.2.2.2.1)

lemma signal_nonneg {w : ℝ} {m : Message} (hw : 0 ≤ w) (hm : good m) :
    0 ≤ signal w m := by
  have hb := good_bounds hm
  exact add_nonneg hb.2.2.2.2.2.2.1 (mul_nonneg hw hm.2.1)

lemma next_d_nonneg {θ : ℝ} {m : Message} (hθ : 0 ≤ θ) (hm : good m) :
    0 ≤ d (next θ m) := by
  have hp := physical_bounds hm.1
  have hxp := hp.1
  have hyp := hp.2.1
  have hzp := hp.2.2.1
  have he := hm.2.1
  have hd : 0 ≤ d m := le_trans he hm.2.2.1
  rw [d_next]
  positivity

lemma next_e_nonneg {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hm : good m) : 0 ≤ e (next θ m) := by
  have hp := physical_bounds hm.1
  have hxp := hp.1
  have hyp := hp.2.1
  have hzp := hp.2.2.1
  have he := hm.2.1
  have hd : 0 ≤ d m := le_trans he hm.2.2.1
  have htd : θ*d m ≤ d m := mul_le_of_le_one_left hd hθ'
  have hte : θ*e m ≤ e m := mul_le_of_le_one_left he hθ'
  have h1 : 0 ≤ 3*x m-θ*d m := by linarith [hp.2.2.2.2.1]
  have h2 : 0 ≤ 6*y m+6*z m-θ*e m := by
    linarith [hp.2.2.2.2.2,hp.2.1,hp.2.2.1]
  have ident : e (next θ m) =
      2/3*θ*d m*(3*x m-θ*d m) +
      1/3*θ*e m*(6*y m+6*z m-θ*e m) := by
    rw [e_next]
    ring
  rw [ident]
  positivity

lemma next_signal_order {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hm : good m) : e (next θ m) ≤ d (next θ m) := by
  have hp := physical_bounds hm.1
  have hxp := hp.1
  have hyp := hp.2.1
  have hzp := hp.2.2.1
  have he := hm.2.1
  have hd : 0 ≤ d m := le_trans he hm.2.2.1
  have hde : 0 ≤ d m-e m := sub_nonneg.mpr hm.2.2.1
  have ident : d (next θ m)-e (next θ m) =
      2*θ*(2*y m*d m+x m*e m+z m*(d m-e m)) +
      θ^2*((d m)^2+2*d m*e m/3+(e m)^2) := by
    rw [d_next,e_next]
    ring
  have hn : 0 ≤ 2*θ*(2*y m*d m+x m*e m+z m*(d m-e m)) +
      θ^2*((d m)^2+2*d m*e m/3+(e m)^2) := by positivity
  linarith [ident]

lemma next_ratio_upper {θ : ℝ} {m : Message} (hm : good m) :
    y (next θ m) ≤ 2*x (next θ m) := by
  have hp := physical_bounds hm.1
  have hxp := hp.1
  have hyp := hp.2.1
  have hzp := hp.2.2.1
  have he := hm.2.1
  have hd : 0 ≤ d m := le_trans he hm.2.2.1
  have hde : 0 ≤ (d m)^2-(e m)^2 := by nlinarith [hm.2.2.1]
  have hyx : 0 ≤ 2*x m-y m := sub_nonneg.mpr hm.2.2.2.1
  have ident : 2*x (next θ m)-y (next θ m) =
      8*x m*y m+3*(y m)^2+2*z m*(2*x m-y m) +
      θ^2*(6*((d m)^2-(e m)^2)+8*d m*e m)/9 := by
    rw [x_next,y_next]
    ring
  have hn : 0 ≤ 8*x m*y m+3*(y m)^2+2*z m*(2*x m-y m) +
      θ^2*(6*((d m)^2-(e m)^2)+8*d m*e m)/9 := by positivity
  linarith [ident]

lemma total_next {θ : ℝ} {m : Message} (hn : 3*x m+3*y m+z m=1) :
    total (next θ m) = 2*total m-3*(total m)^2-2*x m*y m+4*θ^2*d m*e m/9 := by
  have hz : z m=1-3*x m-3*y m := by linarith
  simp only [total,x_next,y_next]
  rw [hz]
  ring

lemma good_next {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hm : good m) : good (next θ m) := by
  refine ⟨physical_next hθ hθ' hm.1, next_e_nonneg hθ hθ' hm,
    next_signal_order hθ hm, next_ratio_upper hm, ?_⟩
  rw [← total, total_next hm.1.2.2.2.2.2]
  have hp := physical_bounds hm.1
  have hxp := hp.1
  have hyp := hp.2.1
  have hzp := hp.2.2.1
  have he := hm.2.1
  have hd : 0 ≤ d m := le_trans he hm.2.2.1
  have hq : 0 ≤ 4*θ^2*d m*e m/9 := by positivity
  have hprod : 0 ≤ (total m-1/4)*(1/3-total m) :=
    mul_nonneg (sub_nonneg.mpr hm.2.2.2.2) (sub_nonneg.mpr hp.2.2.2.1)
  have hs := sq_nonneg (x m-y m)
  dsimp [total] at *
  nlinarith

lemma initial_good : good initial := by norm_num [good,physical,initial,x,y,z,d,e]

lemma trajectory_good {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (n : ℕ) :
    good (trajectory θ n) := by
  induction n with
  | zero => exact initial_good
  | succ n ih => exact good_next hθ hθ' ih

lemma d_next_lower {θ : ℝ} {m : Message} (hθ : 0 ≤ θ) (hm : good m) :
    θ/6*d m ≤ d (next θ m) := by
  have hb := good_bounds hm
  have hp := physical_bounds hm.1
  have hxp := hp.1
  have hyp := hp.2.1
  have hzp := hp.2.2.1
  have he := hm.2.1
  have hd : 0 ≤ d m := le_trans he hm.2.2.1
  have h1 : 0 ≤ 2*θ*(x m-1/12)*d m := by
    have hx := sub_nonneg.mpr hb.1
    positivity
  have h2 : 0 ≤ 2*θ*((2*y m+z m)*d m+(x m+y m)*e m) := by positivity
  have h3 : 0 ≤ θ^2*((d m)^2+2*d m*e m+2*(e m)^2)/3 := by positivity
  rw [d_next]
  nlinarith

lemma signal_next_lower {θ w : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) (hm : good m) :
    θ/12*signal w m ≤ signal w (next θ m) := by
  have h1 := d_next_lower hθ hm
  have h2 := next_e_nonneg hθ hθ' hm
  have h3 : w*e m ≤ e m := mul_le_of_le_one_left hm.2.1 hw'
  have h4 : 0 ≤ w*e (next θ m) := mul_nonneg hw h2
  have h5 : 0 ≤ θ*(d m-e m) := mul_nonneg hθ (sub_nonneg.mpr hm.2.2.1)
  have h6 : 0 ≤ θ*(e m-w*e m) := mul_nonneg hθ (sub_nonneg.mpr h3)
  dsimp [signal]
  nlinarith

lemma blind_good {m : Message} (hm : good m) : good (blind m) := by
  have hp := physical_bounds hm.1
  have hxp := hp.1
  have hyp := hp.2.1
  have hzp := hp.2.2.1
  have hn := hm.1.2.2.2.2.2
  rcases hm with ⟨_,_,_,hyx,hU⟩
  have h : (0 ≤ x m ∧ 0 ≤ x m ∧ 0 ≤ y m ∧ 0 ≤ y m ∧
      0 ≤ z m ∧ 3*x m+3*y m+z m=1) ∧
      0 ≤ (0:ℝ) ∧ 0 ≤ (0:ℝ) ∧ y m ≤ 2*x m ∧ 1/4 ≤ x m+y m :=
    ⟨⟨hp.1,hp.1,hp.2.1,hp.2.1,hp.2.2.1,hn⟩,by norm_num,by norm_num,hyx,hU⟩
  simpa [good,physical,blind,x,y,z,d,e] using h

end
end ThreeStateFitch
