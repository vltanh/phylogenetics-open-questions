module

public import RareLandscape.Compact
public import RareLandscape.Vanish

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]
variable (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
variable {l : Filter I} {ε β : I → ℝ} {r : ℝ}
open Real

lemma ratio_proxy (t : I → Times V) (w : Times V)
    (he : Ray l ε) (hb : Ray l β)
    (hr : Tendsto (fun i => ε i / β i) l (𝓝 r)) (hr' : r * log r = 0)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => ratio (β i) (t i) e) l (𝓝 (w e)))
    (hv : ∀ᶠ i in l, ValidTime P F T (ε i) (t i))
    (hw : NonnegTimes T w)
    (u : Pattern X S → ℝ) (hu : ∀ y, LeadingPoly T P.pi F.Q w y < u y) :
    ∃ G : I → ℝ, Tendsto G l
      (𝓝 (r * (C1 P + LogCoeff P u) - ExitRate P.pi F.Q * Length T w)) ∧
      ∀ᶠ i in l, (FitScore P F T (ε i) (t i) - Center P F T (ε i)) / β i ≤ G i := by
  let z (i : I) := ratio (β i) (t i)
  have h₁ : ∀ᶠ i in l, ValidTime P F T (ε i) (scaled (β i) (z i)) := by
    filter_upwards [hv,hb.pos] with i hi hi'
    rwa [show z i = _ from rfl,ratio_mul _ hi']
  have hh := proxy_limit P F T z w he hb hr hr' hz (fun _ => u) u
    (fun _ => tendsto_const_nhds) (fun y => (poly_nonneg P F T w hw y).trans_lt (hu y))
  refine ⟨_,hh,?_⟩
  filter_upwards [proxy_upper P F T z w he hb hz h₁ u hu,hb.pos] with i hi hi'
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hi'.le
  rw [show scaled (β i) (z i) = t i from ratio_mul _ hi' _] at hi ⊢
  exact hi

lemma no_escape [l.NeBot] (hs : 2 ≤ Fintype.card S) (t : I → Times V) (w : Times V)
    (he : Ray l ε) (hb : Ray l β)
    (hr : Tendsto (fun i => ε i / β i) l (𝓝 0))
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => ratio (β i) (t i) e) l (𝓝 (w e)))
    (hv : ∀ᶠ i in l, ValidTime P F T (ε i) (t i))
    (hw : NonnegTimes T w) (hL : ∀ᶠ i in l, Length T (t i) = β i)
    (hc : ∀ᶠ i in l, FitScore P F T (ε i) (fun _ => ε i) - ε i ≤
      FitScore P F T (ε i) (t i)) : False := by
  obtain ⟨G,hG,hu⟩ := ratio_proxy P F T t w he hb hr (by simp) hz hv hw
    (fun y => LeadingPoly T P.pi F.Q w y + 1) (fun _ => lt_add_one _)
  have h₁ : Length T w = 1 := by
    refine tendsto_nhds_unique (length_limit T (fun i => ratio (β i) (t i)) w hz) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hL,hb.pos] with i hi hi'
    rw [ratio_length,hi,div_self hi'.ne']
  have hh := ((trial_limit P F T (fun _ => 1) (fun _ _ => zero_lt_one) he).sub_const 1).mul hr
  have h₂ := le_of_tendsto_of_tendsto hh hG (by
    filter_upwards [hu,he.pos,hb.pos,hc] with i h₀ hε hβ ht
    refine le_trans ?_ h₀
    rw [Reduced,show scaled (ε i) (fun _ : V × V => 1) = fun _ => ε i by funext e; simp [scaled]]
    field_simp
    linarith)
  rw [h₁,zero_mul,zero_sub,mul_one,mul_zero] at h₂
  linarith [exit_pos P F hs]

/-- Every fit competitive with the all-short trial has length O(ε). -/
theorem competitive_lengths (hs : 2 ≤ Fintype.card S) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε t,
      0 < ε → ε < δ → ValidTime P F T ε t →
      FitScore P F T ε (fun _ => ε) - ε ≤ FitScore P F T ε t →
      Length T t ≤ C * ε := by
  by_contra! hn
  have h (n : ℕ) := hn ((n:ℝ)+1) (1/((n:ℝ)+1)) (by positivity) (by positivity)
  choose x t hx h₀ hv hc hL using h
  let B (n : ℕ) := Length T (t n)
  have he := small_seq hx (fun n => (h₀ n).le)
  have hp (n : ℕ) : 0 < B n := lt_trans (mul_pos (by positivity) (hx n)) (hL n)
  have hb : Ray atTop B := ⟨competitive_vanish P F T hs he t (Eventually.of_forall hv)
    (Eventually.of_forall hc),Eventually.of_forall hp⟩
  have hr : Ray atTop (fun n => x n / B n) := by
    refine small_seq (fun n => div_pos (hx n) (hp n)) (fun n => ?_)
    rw [div_le_div_iff₀ (hp n) (by positivity),one_mul,mul_comm]
    exact (hL n).le
  obtain ⟨w,hw,φ,hφ,hz⟩ := compact_subseq T (fun n => ratio (B n) (t n)) 1 zero_le_one
    (fun n => ratio_bound T (B n) (hp n) (t n) (hv n).1 1 (by simp [B]))
  exact no_escape P F T hs (t ∘ φ) w (he.comp hφ.tendsto_atTop) (hb.comp hφ.tendsto_atTop)
    (hr.lim.comp hφ.tendsto_atTop) hz (Eventually.of_forall fun i => hv (φ i)) hw
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun i => hc (φ i))

end RareLandscapeProof
