module

public import RareLandscape.Proxy
public import RareLandscape.Stochastic

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]
variable (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
variable {l : Filter I} {ε β : I → ℝ} {r : ℝ}
open Real

omit [Fintype X] [DecidableEq X] in
lemma poly_nonneg (z : Times V) (hz : NonnegTimes T z) (y : Pattern X S) :
    0 ≤ LeadingPoly T P.pi F.Q z y := by
  classical
  exact sum_nonneg fun η _ => mul_nonneg (P.positive _).le <| prod_nonneg
    fun e he => mul_nonneg (coeff_pos P F _ _).le (pow_nonneg (hz e he) _)

omit [DecidableEq X] in
lemma trial_valid (z : Times V) (hz : ∀ e ∈ T.arcs, 0 < z e) (he : Ray l ε) :
    ∀ᶠ i in l, ValidTime P F T (ε i) (scaled (ε i) z) := by
  classical
  have h (y : Pattern X S) : ∀ᶠ i in l, 0 < Residue P F T (ε i) z y :=
    (residue_limit P F T (fun _ => z) z he (fun _ _ => tendsto_const_nhds) y).eventually
      (lt_mem_nhds (poly_pos P F T z hz y))
  filter_upwards [eventually_all.mpr h,he.pos] with i hi hi'
  refine ⟨fun e he => (mul_pos hi' (hz e he)).le,fun y _ => ?_⟩
  exact (div_pos_iff_of_pos_right (pow_pos hi' _)).mp (hi y)

lemma trial_limit (z : Times V) (hz : ∀ e ∈ T.arcs, 0 < z e) (he : Ray l ε) :
    Tendsto (fun i => Reduced P F T (ε i) (scaled (ε i) z)) l
      (𝓝 (C1 P + CoeffScore P F T z)) := by
  have hr : Tendsto (fun i => ε i / ε i) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he.pos] with i hi using (div_self hi.ne').symm
  have h := proxy_limit P F T (fun _ => z) z he he hr (by simp) (fun _ _ => tendsto_const_nhds)
    (fun i => Residue P F T (ε i) z) (LeadingPoly T P.pi F.Q z)
    (residue_limit P F T (fun _ => z) z he (fun _ _ => tendsto_const_nhds))
    (poly_pos P F T z hz)
  rw [one_mul,add_sub_assoc] at h
  refine h.congr' ?_
  filter_upwards [he.pos] with i hi
  rw [proxy_eq _ _ _ _ _ hi]
  rfl

omit [Fintype V] in
lemma center_limit (he : Ray l ε) : Tendsto (fun i => Center P F T (ε i)) l (𝓝 (C0 P)) := by
  convert ((mul_log_tendsto he.lim).mul_const (K P F T)).const_add (C0 P) using 2
  · unfold Center; ring
  · simp

lemma trial_score (z : Times V) (hz : ∀ e ∈ T.arcs, 0 < z e) (he : Ray l ε) :
    Tendsto (fun i => FitScore P F T (ε i) (scaled (ε i) z)) l (𝓝 (C0 P)) := by
  have h := ((trial_limit P F T z hz he).mul he.lim).add (center_limit P F T he)
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [he.pos] with i hi
  rw [Reduced,div_mul_cancel₀ _ hi.ne',sub_add_cancel]

lemma score_nonpos (ε : ℝ) (hε : 0 ≤ ε) (t : Times V) (ht : NonnegTimes T t) :
    FitScore P F T ε t ≤ 0 :=
  sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (truth_nonneg P ε hε y)
    (log_nonpos (fit_probability P F T t ht y).1 (fit_probability P F T t ht y).2)

lemma below_profile (ε : ℝ) (hε : 0 ≤ ε) (t : Times V) (ht : ValidTime P F T ε t) :
    FitScore P F T ε t ≤ Profile P F T ε :=
  le_csSup ⟨0,by rintro _ ⟨t,ht,rfl⟩; exact score_nonpos P F T ε hε t ht.1⟩ ⟨t,ht,rfl⟩

lemma proxy_upper (z : I → Times V) (w : Times V) (he : Ray l ε) (hb : Ray l β)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => z i e) l (𝓝 (w e)))
    (hv : ∀ᶠ i in l, ValidTime P F T (ε i) (scaled (β i) (z i)))
    (u : Pattern X S → ℝ) (hu : ∀ y, LeadingPoly T P.pi F.Q w y < u y) :
    ∀ᶠ i in l, FitScore P F T (ε i) (scaled (β i) (z i)) ≤
      Proxy P F T (ε i) (β i) (scaled (β i) (z i)) u := by
  have h (y : Pattern X S) : ∀ᶠ i in l, Residue P F T (β i) (z i) y < u y :=
    (residue_limit P F T z w hb hz y).eventually (gt_mem_nhds (hu y))
  filter_upwards [eventually_all.mpr h,he.pos,hb.pos,hv] with i hi hε hβ ht
  rw [score_split,Proxy]
  refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
  rcases (truth_nonneg P _ hε.le y).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left (log_le_log (ht.2 y h) ?_) h.le
  rw [mul_comm]
  exact ((div_lt_iff₀ (pow_pos hβ _)).mp (hi y)).le

end RareLandscapeProof
