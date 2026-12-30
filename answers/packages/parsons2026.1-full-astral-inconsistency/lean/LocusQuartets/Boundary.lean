module

public import LocusQuartets.Secant

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology Set

/-- Exact sign classification on the interval of central branch lengths. -/
def Crossing (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < q t ∧ q t < t ∧ F t (q t) = 0 ∧
    (∀ s, 0 ≤ s → s < q t → F t s < 0) ∧
    (∀ s, q t < s → s ≤ t → 0 < F t s)

namespace Secants

variable {F : ℝ → ℝ → ℝ} {a b : ℝ}

theorem along (h : Secants F b) (x y : ℝ → ℝ)
    (hx : ∀ᶠ t in 𝓝[>] 0, 0 ≤ x t ∧ x t < y t ∧ y t ≤ t) :
    Tendsto (fun t => (F t (y t) - F t (x t))/(y t - x t)) (𝓝[>] 0) (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [time_pos,hx,eventually_comap.mp (Metric.tendsto_nhds.mp h ε hε)]
    with t ht hs hm
  let u : Extension := ⟨t,x t,y t-x t,ht,hs.1,sub_pos.mpr hs.2.1,by rw [add_sub_cancel]; exact hs.2.2⟩
  simpa only [u,add_sub_cancel] using hm u rfl

theorem end_signs (h : Secants F b) (ha : 0 < a) (hb : 0 < b)
    (hl : Leading 2 (fun t => F t (2*t^3)) (-a)) :
    ∀ᶠ t in 𝓝[>] 0, 0 < 2*t^3 ∧ 2*t^3 < t ∧ F t (2*t^3) < 0 ∧ 0 < F t t := by
  have width : Leading 1 (fun t => t - 2*t^3) 1 := by
    simpa only [sub_zero] using Leading.time.sub
      (((Leading.power 3).cmul 2).lower (by decide))
  have ht := (width.eventually_pos one_pos).mono fun _ he => sub_pos.mp he
  have hs := h.along (fun t => 2*t^3) (fun t => t) (by
    filter_upwards [time_pos,ht] with t hp he
    exact ⟨by positivity,he,le_rfl⟩)
  have hr := (width.left (Leading.at_zero.mpr hs)).add (hl.lower (by decide))
  have hp : ∀ᶠ t in 𝓝[>] 0, 0 < F t t := by
    filter_upwards [hr.eventually_pos (by simpa using hb),ht] with t he hlt
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', sub_add_cancel] at he
  have hneg := (hl.cmul (-1)).eventually_pos (by simpa using ha)
  filter_upwards [time_pos,ht,hp,hneg] with t h₀ h₁ h₂ h₃
  exact ⟨by positivity,h₁,by linarith,h₂⟩

theorem exact_boundary (h : Secants F b) (ha : 0 < a) (hb : 0 < b)
    (hl : Leading 2 (fun t => F t (2*t^3)) (-a)) :
    ∃ q : ℝ → ℝ, Leading 2 q (a/b) ∧ ∀ᶠ t in 𝓝[>] 0, Crossing F q t := by
  have hs := h.end_signs ha hb hl
  have hex : ∀ᶠ t in 𝓝[>] 0, ∃ s, 2*t^3 < s ∧ s < t ∧ F t s = 0 := by
    filter_upwards [hs,h.regular hb] with t hh hr
    have cont := hr.2.mono (Icc_subset_Icc hh.1.le (le_refl t))
    obtain ⟨s,hs₀,he⟩ := intermediate_value_Icc hh.2.1.le cont
      (show (0:ℝ) ∈ Icc (F t (2*t^3)) (F t t) from ⟨hh.2.2.1.le,hh.2.2.2.le⟩)
    exact ⟨s,lt_of_le_of_ne hs₀.1 (fun e => by rw [← e] at he; linarith [hh.2.2.1]),
      lt_of_le_of_ne hs₀.2 (fun e => by rw [e] at he; linarith [hh.2.2.2]),he⟩
  classical
  let q (t : ℝ) :=
    if he : ∃ s, 2*t^3 < s ∧ s < t ∧ F t s = 0 then he.choose else 0
  have hq : ∀ᶠ t in 𝓝[>] 0, 2*t^3 < q t ∧ q t < t ∧ F t (q t) = 0 := by
    filter_upwards [hex] with t he
    simpa only [q,dite_eq_left he] using he.choose_spec

  refine ⟨q,?_,?_⟩
  · have hg := h.along (fun t => 2*t^3) q (by
      filter_upwards [hs,hq] with t he hn
      exact ⟨he.1.le,hn.1,hn.2.1.le⟩)
    have h₂ := (Leading.power 3).cmul 2 |>.lower (k:=2) (by decide)
    have hd := (show Tendsto _ _ _ from hl).neg.div hg hb.ne'
    have he := (show Tendsto _ _ _ from h₂).add hd
    rw [neg_neg,zero_add] at he
    apply he.congr'
    filter_upwards [hs,hq,time_pos] with t h₀ ht hpos
    simp only [Pi.div_apply,ht.2.2,zero_sub]
    have hne := h₀.2.2.1.ne
    have hdiff := (sub_pos.mpr ht.1).ne'
    field_simp
    ring
  · filter_upwards [hs,hq,h.regular hb] with t he hn hr
    have hp := he.1.trans hn.1
    have hx : q t ∈ Icc 0 t := ⟨hp.le,hn.2.1.le⟩
    refine ⟨hp,hn.2.1,hn.2.2,?_,?_⟩
    · intro s hs hlt
      rw [← hn.2.2]
      exact hr.1 ⟨hs,(hlt.trans hn.2.1).le⟩ hx hlt
    · intro s hgt hs
      rw [← hn.2.2]
      exact hr.1 hx ⟨(hp.trans hgt).le,hs⟩ hgt

end Secants

end LocusQuartets
