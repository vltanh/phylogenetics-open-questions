import CertifiedInformation.Defs

noncomputable section
namespace CertifiedInformation
open Finset

def Bracket (c u : ℝ) (x : Jet) : Prop :=
  0 ≤ x.1 ∧ -c*x.1 ≤ x.2 ∧ x.2 ≤ u*x.1

theorem bracket_zero (c u : ℝ) : Bracket c u jzero := by
  simp [Bracket, jzero]

theorem bracket_add {c u : ℝ} {x y : Jet}
    (hx : Bracket c u x) (hy : Bracket c u y) : Bracket c u (jadd x y) := by
  rcases hx with ⟨hx0, hx1, hx2⟩
  rcases hy with ⟨hy0, hy1, hy2⟩
  dsimp [Bracket, jadd]
  constructor
  · linarith
  constructor <;> nlinarith

theorem bracket_scale {c u a : ℝ} {x : Jet}
    (ha : 0 ≤ a) (hx : Bracket c u x) : Bracket c u (jscale a x) := by
  rcases hx with ⟨h0, h1, h2⟩
  dsimp [Bracket, jscale]
  refine ⟨mul_nonneg ha h0, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha]

theorem bracket_mix {c u a : ℝ} {x y : Jet}
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : Bracket c u x) (hy : Bracket c u y) : Bracket c u (jmix a x y) :=
  bracket_add (bracket_scale ha hx) (bracket_scale (sub_nonneg.mpr ha1) hy)

theorem bracket_mutation {c u v a b : ℝ} {x : Jet}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbv : b ≤ (v-u)*a)
    (hx : Bracket c u x) : Bracket c v (jmul (a,b) x) := by
  rcases hx with ⟨h0, h1, h2⟩
  dsimp [Bracket, jmul]
  refine ⟨mul_nonneg ha h0, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_nonneg hb h0]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_right hbv h0]

theorem bracket_coalescence {c u a t : ℝ} {x : Jet}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hx : Bracket c u x) :
    Bracket (c+t) u (jmul (a,-t*a) x) := by
  rcases hx with ⟨h0, h1, h2⟩
  dsimp [Bracket, jmul]
  refine ⟨mul_nonneg ha h0, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_nonneg (mul_nonneg ht ha) h0]

theorem bracket_sum {ι : Type*} (s : Finset ι) {c u : ℝ} {x : ι → Jet}
    (hx : ∀ i ∈ s, Bracket c u (x i)) :
    Bracket c u (∑ i ∈ s, (x i).1, ∑ i ∈ s, (x i).2) := by
  refine ⟨sum_nonneg fun i hi => (hx i hi).1, ?_, ?_⟩
  · simpa only [mul_sum] using sum_le_sum (fun i hi => (hx i hi).2.1)
  · simpa only [mul_sum] using sum_le_sum (fun i hi => (hx i hi).2.2)

theorem slope_zero {c u : ℝ} {x : Jet} (hx : Bracket c u x) (h : x.1 = 0) :
    x.2 = 0 := by
  have := hx.2
  simp only [h, mul_zero, neg_mul] at this
  linarith [this.1, this.2]

theorem fisher_nonneg {x : Jet} (h : 0 ≤ x.1) : 0 ≤ fisher x :=
  div_nonneg (sq_nonneg _) h

theorem bracket_fisher {c u : ℝ} {x : Jet}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hx : Bracket c u x) :
    fisher x ≤ x.1 * (c^2+u^2) := by
  by_cases hp : x.1 = 0
  · simp [fisher, hp]
  have hp' : 0 < x.1 := lt_of_le_of_ne hx.1 (Ne.symm hp)
  apply (div_le_iff₀ hp').2
  by_cases hd : 0 ≤ x.2
  · have hprod := mul_nonneg (sub_nonneg.mpr hx.2.2)
      (add_nonneg (mul_nonneg hu hp'.le) hd)
    have hc2 := mul_nonneg (sq_nonneg c) (sq_nonneg x.1)
    dsimp [fisher] at *
    nlinarith
  · have hneg : 0 ≤ -x.2 := le_of_lt (neg_pos.mpr (lt_of_not_ge hd))
    have hlo : -x.2 ≤ c*x.1 := by linarith [hx.2.1]
    have hprod := mul_nonneg (sub_nonneg.mpr hlo)
      (add_nonneg (mul_nonneg hc hp'.le) hneg)
    have hu2 := mul_nonneg (sq_nonneg u) (sq_nonneg x.1)
    dsimp [fisher] at *
    nlinarith

theorem fisher_coarsening {ι : Type*} (s : Finset ι) (x : ι → Jet)
    (hp : ∀ i ∈ s, 0 ≤ (x i).1)
    (hz : ∀ i ∈ s, (x i).1 = 0 → (x i).2 = 0) :
    fisher (∑ i ∈ s, (x i).1, ∑ i ∈ s, (x i).2) ≤
      ∑ i ∈ s, fisher (x i) := by
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => fisher_nonneg (hp i hi)) hp
    (fun i hi => show (x i).2^2 ≤ fisher (x i) * (x i).1 from by
      by_cases h : (x i).1 = 0
      · simp [h, hz i hi h, fisher]
      · simp [fisher, div_mul_cancel₀ _ h])
  dsimp [fisher]
  exact div_le_of_le_mul₀ (sum_nonneg hp)
    (sum_nonneg fun i hi => fisher_nonneg (hp i hi)) (by simpa [mul_comm] using hc)

theorem active_bounds {d r : ℕ} (hr : r ≤ d+2) :
    0 ≤ active d r ∧ active d r ≤ 1 := by
  have hden : (0 : ℝ) < d+2 := by positivity
  refine ⟨by unfold active; positivity, ?_⟩
  unfold active
  apply (div_le_one hden).2
  exact_mod_cast hr

theorem both_bounds {d r : ℕ} (hr : r ≤ d+2) :
    0 ≤ both d r ∧ both d r ≤ 1 := by
  have hn : r*(r-1) ≤ (d+2)*(d+1) := by
    have hs : r-1 ≤ d+1 := by omega
    exact Nat.mul_le_mul hr hs
  unfold both
  constructor
  · positivity
  · apply (div_le_one (by positivity)).2
    exact_mod_cast hn

theorem C_nonneg {θ : ℝ} (hθ : 0 < θ) (d : ℕ) : 0 ≤ C θ d := by
  unfold C
  exact sum_nonneg fun j hj => by positivity

theorem C_succ (θ : ℝ) (d : ℕ) : C θ (d+1) = C θ d + 1/(θ+(d+1)) := by
  simp [C, sum_range_succ]

theorem den_pos {θ z : ℝ} (h : admissible θ z) (j : ℕ) :
    0 < den θ z (j+1) := by
  have hj : (0 : ℝ) ≤ j := by positivity
  have hz : z-1 < 1/θ := by linarith [h.2.2]
  have ht : (z-1)*θ < 1 := (lt_div_iff₀ h.1).1 hz
  dsimp [den]
  push_cast
  nlinarith

theorem budget_nonneg {θ z : ℝ} (h : admissible θ z) (d : ℕ) :
    0 ≤ G θ z d ∧ 0 ≤ L θ z d ∧ 0 ≤ V θ z d ∧ 0 ≤ U θ z d ∧ 0 ≤ H θ z d := by
  have hθ := h.1
  have hG : 0 ≤ G θ z d := by
    unfold G
    exact prod_nonneg fun j hj => div_nonneg (by positivity) (den_pos h j).le
  have hL : 0 ≤ L θ z d := by
    unfold L
    exact sum_nonneg fun j hj => div_nonneg (mul_nonneg h.1.le (by linarith [h.2.1]))
      (den_pos h j).le
  have hV : 0 ≤ V θ z d := by
    unfold V
    exact sum_nonneg fun j hj => by
      apply div_nonneg
      · have : 0 < z := by linarith [h.2.1]
        positivity
      · positivity
  exact ⟨hG, hL, hV, mul_nonneg hG hL, mul_nonneg hG (add_nonneg (sq_nonneg _) hV)⟩

end CertifiedInformation
