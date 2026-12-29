import BoundedCFN.Interior

namespace BoundedCFN

theorem inward_parameters {a b lo c s : ℝ} (hband : Band a b lo c)
    (hs : 0 < s) (hwidth : 2*s < b-a) (hint : s < c-lo)
    (hgap : s*((a+b)^2+4*(b-a)) < c*(a+b)^2-4*a*b) :
    Band (a+s) (b-s) lo (c-s) ∧
      4*(a+s)*(b-s) < (c-s)*((a+s)+(b-s))^2 := by
  rcases hband with ⟨ha,hab,hb,hlo,hlc,hc⟩
  constructor
  · dsimp [Band]
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · exact hlo
    constructor <;> linarith
  · have hsum : (a+s)+(b-s) = a+b := by ring
    rw [hsum]
    nlinarith [sq_nonneg s]

theorem inward_step_properties {a b lo c : ℝ} (hband : Band a b lo c)
    (hint : lo < c) (hth : 4*a*b < c*(a+b)^2) :
    0 < inwardStep a b lo c ∧
    lo < c-inwardStep a b lo c ∧
    Band (a+inwardStep a b lo c) (b-inwardStep a b lo c) lo (c-inwardStep a b lo c) ∧
    4*(a+inwardStep a b lo c)*(b-inwardStep a b lo c) <
      (c-inwardStep a b lo c)*((a+inwardStep a b lo c)+(b-inwardStep a b lo c))^2 := by
  have hD : 0 < b-a := sub_pos.mpr hband.2.1
  have hL : 0 < (a+b)^2+4*(b-a) := by nlinarith [sq_nonneg (a+b)]
  have hg : 0 < c*(a+b)^2-4*a*b := sub_pos.mpr hth
  have hs : 0 < inwardStep a b lo c := by
    dsimp [inwardStep]
    apply lt_min
    · positivity
    · apply lt_min
      · exact div_pos (sub_pos.mpr hint) (by norm_num)
      · positivity
  have h1 : inwardStep a b lo c ≤ (b-a)/4 := min_le_left _ _
  have h2 : inwardStep a b lo c ≤ (c-lo)/2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : inwardStep a b lo c ≤
      (c*(a+b)^2-4*a*b)/(2*((a+b)^2+4*(b-a))) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hw : 2*inwardStep a b lo c < b-a := by linarith
  have hi : inwardStep a b lo c < c-lo := by linarith
  have hx : inwardStep a b lo c*((a+b)^2+4*(b-a)) < c*(a+b)^2-4*a*b := by
    have hd : 0 < 2*((a+b)^2+4*(b-a)) := by positivity
    have hh := (le_div_iff₀ hd).mp h3
    nlinarith
  exact ⟨hs,by linarith, inward_parameters hband hs hw hi hx⟩

end BoundedCFN
