import StickyStar.Triangles

namespace StickyStar
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

theorem range_nonneg (U : Family X) (low high : ScalarFamily X)
    (hU : Extremes U low high) {r a b : X} (h : Active r a b) :
    0 ≤ high r a b-low r a b := by
  have hh := hU.upper r a b h a b h.2.2
  rw [hU.cherry r a b h] at hh
  linarith

theorem baseline_distance (U : Family X) (low high : ScalarFamily X)
    (hU : Extremes U low high) {r a b : X} (h : Active r a b) :
    distance (fun _ _ => 0) (U r a b) = high r a b-low r a b := by
  have hmax : fmax (fun e : Edge X => 0-U r a b e.1.1 e.1.2) = -low r a b := by
    apply le_antisymm
    · apply fmax_le
      intro e
      have hh := hU.lower r a b h e.1.1 e.1.2 e.2
      linarith
    · have hh := le_fmax (fun e : Edge X => 0-U r a b e.1.1 e.1.2) ⟨(a,b),h.2.2⟩
      change 0-U r a b a b ≤ _ at hh
      rw [hU.cherry r a b h] at hh
      linarith
  have hmin : fmin (fun e : Edge X => 0-U r a b e.1.1 e.1.2) = -high r a b := by
    apply le_antisymm
    · have hh := fmin_le (fun e : Edge X => 0-U r a b e.1.1 e.1.2) ⟨(r,a),h.1⟩
      change _ ≤ 0-U r a b r a at hh
      rw [hU.root r a b h a (Ne.symm h.1)] at hh
      linarith
    · apply le_fmin
      intro e
      have hh := hU.upper r a b h e.1.1 e.1.2 e.2
      linarith
  unfold distance oscillation
  rw [hmax,hmin]
  ring

theorem distance_support (U : Family X) (low high : ScalarFamily X)
    (hU : Extremes U low high) (v : Array X)
    {r a b : X} (h : Active r a b) :
    high r a b-low r a b + (v a b-rootMin v r) ≤ distance v (U r a b) := by
  rcases rootMin_attained v r with ⟨x,hx,heq⟩
  have hh := difference_le_oscillation (fun y z => v y z-U r a b y z)
    h.2.2 (Ne.symm hx)
  rw [hU.cherry r a b h, hU.root r a b h x hx] at hh
  change _ ≤ distance v (U r a b) at hh
  rw [heq]
  linarith

theorem square_support (d R s : ℝ) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (h : R+s ≤ d) : R^2+2*R*s ≤ d^2 := by
  have hsquare : 0 ≤ (d-R)^2 := sq_nonneg (d-R)
  have hproduct := mul_nonneg hR (sub_nonneg.mpr h)
  nlinarith

theorem individual_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (v : Array X) {r a b : X}
    (h : Active r a b) (hw : 0 ≤ w r a b) :
    2*w r a b*(high r a b-low r a b)*(v a b-rootMin v r) ≤
      w r a b*(distance v (U r a b))^2-
      w r a b*(distance (fun _ _ => 0) (U r a b))^2 := by
  have hδ := oscillation_nonneg (fun x y => v x y-U r a b x y)
  have hR := range_nonneg U low high hU h
  have hh := square_support (distance v (U r a b))
    (high r a b-low r a b) (v a b-rootMin v r) hδ hR
    (distance_support U low high hU v h)
  have hm := mul_le_mul_of_nonneg_left hh hw
  rw [baseline_distance U low high hU h]
  nlinarith

theorem perturbation_support (c s R : ℝ) (hR : 0 ≤ R) (hs : |s| ≤ R) :
    2*s-|c-2| *R ≤ c*s := by
  have h₁ : -|(c-2)*s| ≤ (c-2)*s := neg_abs_le _
  have h₂ : |c-2| * |s| ≤ |c-2| *R := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  rw [abs_mul] at h₁
  nlinarith

/-- Actual squared-distance objective, with an explicit open weight/range margin. -/
theorem robust_gap (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (v : Array X) (hs : Symmetric v) :
    objective U w (fun _ _ => 0) +
      (1/3-coefficientError w low high)*oscillation v ≤ objective U w v := by
  have hterm : ∀ r a b, Active r a b →
      2*(v a b-rootMin v r) -
        |2*w r a b*(high r a b-low r a b)-2| *oscillation v ≤
      w r a b*(distance v (U r a b))^2-
        w r a b*(distance (fun _ _ => 0) (U r a b))^2 := by
    intro r a b h
    exact (perturbation_support _ _ _ (oscillation_nonneg v) (support_abs_bound v h)).trans
      (individual_gap U low high w hU v h (hw r a b h))
  have hsum := tripleSum_mono _ _ hterm
  rw [tripleSum_sub (fun r a b => w r a b * (distance v (U r a b)) ^ 2),
    tripleSum_sub, tripleSum_smul] at hsum
  have he : tripleSum (fun r a b =>
      |2 * w r a b * (high r a b - low r a b) - 2| * oscillation v) =
      oscillation v * coefficientError w low high := calc
    _ = tripleSum (fun r a b =>
          oscillation v * |2 * w r a b * (high r a b - low r a b) - 2|) :=
      tripleSum_congr _ _ (fun _ _ _ _ => mul_comm _ _)
    _ = _ := tripleSum_smul (oscillation v) _
  rw [he] at hsum
  change 2*supportSum v - oscillation v*coefficientError w low high ≤
    objective U w v-objective U w (fun _ _ => 0) at hsum
  have hc := support_coercive v hs
  nlinarith

theorem unique_star (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (herr : coefficientError w low high < 1/3)
    (v : Array X) (hs : Symmetric v)
    (hbest : objective U w v ≤ objective U w (fun _ _ => 0)) :
    ∃ c : ℝ, ∀ a b, a ≠ b → v a b = c := by
  have hg := robust_gap U low high w hU hw v hs
  have hn := oscillation_nonneg v
  have hz : oscillation v = 0 := by
    by_contra hne
    have hp : 0 < oscillation v := lt_of_le_of_ne hn (Ne.symm hne)
    have hproduct := mul_pos (show 0 < 1/3-coefficientError w low high by linarith) hp
    nlinarith
  exact (oscillation_zero_iff v).mp hz

theorem approximate_mean_error (U : Family X) (low high w : ScalarFamily X)
    (hU : Extremes U low high) (hw : ∀ r a b, Active r a b → 0 ≤ w r a b)
    (herr : coefficientError w low high < 1/3)
    (v : Array X) (hs : Symmetric v) (ε : ℝ)
    (hnear : objective U w v ≤ objective U w (fun _ _ => 0)+ε) :
    oscillation v ≤ ε/(1/3-coefficientError w low high) := by
  have hg := robust_gap U low high w hU hw v hs
  apply (le_div_iff₀ (by linarith : 0 < 1/3-coefficientError w low high)).mpr
  nlinarith

end StickyStar
