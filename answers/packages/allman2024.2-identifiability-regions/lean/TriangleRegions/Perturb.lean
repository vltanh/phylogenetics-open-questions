module

public import TriangleRegions.Continuity

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

theorem cubic_rise {f : ℝ → ℝ} {r l c k : ℝ}
    (expand : ∀ δ, f (r+δ) = f r + δ*(l+δ*(c+δ*k)))
    (zero : f r = 0) (turn : l = 0 → 0 < c) : ∃ᶠ t in 𝓝 r, 0 < f t := by
  have right : Tendsto (fun δ => r+δ) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
    simpa using (show ContinuousAt (fun δ => r+δ) 0 by fun_prop).continuousWithinAt
      (s := Ioi 0) |>.tendsto
  have left : Tendsto (fun δ => r+δ) (𝓝[<] (0 : ℝ)) (𝓝 r) := by
    simpa using (show ContinuousAt (fun δ => r+δ) 0 by fun_prop).continuousWithinAt
      (s := Iio 0) |>.tendsto
  let g := fun δ => l+δ*(c+δ*k)
  have cont : ContinuousAt g 0 := by unfold g; fun_prop
  rw [frequently_iff]
  intro U h
  rcases lt_trichotomy l 0 with neg|eq|pos
  · have n : ∀ᶠ δ in 𝓝 0, g δ < 0 :=
      cont.eventually_lt continuousAt_const (by simpa [g])
    obtain ⟨δ,hd,hh,hδ⟩ := ((left.eventually (eventually_mem_set.mpr h)).and
      ((n.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
    refine ⟨r+δ,hd,?_⟩
    rw [expand,zero,zero_add]
    exact mul_pos_of_neg_of_neg hδ hh
  · have n : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < c+δ*k :=
      positive_near (by simpa using turn eq) (by fun_prop)
    obtain ⟨δ,hd,hh,hδ⟩ := ((right.eventually (eventually_mem_set.mpr h)).and
      ((n.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
    refine ⟨r+δ,hd,?_⟩
    rw [expand,zero,zero_add,eq,zero_add]
    exact mul_pos hδ (mul_pos hδ hh)
  have n := positive_near (show 0 < g 0 by simpa [g]) cont
  obtain ⟨δ,hd,hh,hδ⟩ := ((right.eventually (eventually_mem_set.mpr h)).and
    ((n.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
  refine ⟨r+δ,hd,?_⟩
  rw [expand,zero,zero_add]
  exact mul_pos hδ hh

namespace Ratio

variable {v : Ratio} {r : ℝ}

theorem N₁_rise (s : v.regular r) (zero : v.N₁ r = 0) :
    ∃ᶠ t in 𝓝 r, 0 < v.N₁ t := by
  have up := s.1.1
  have r₀ := s.2.1
  have gap := sub_pos.mpr s.1.2
  apply cubic_rise (k:=(1-v.a)*v.u^2)
    (c:=3*r*((1-v.a)*v.u^2)+2*(v.u-v.a-v.b)*v.u)
    (l:=3*r^2*((1-v.a)*v.u^2)+2*r*(2*(v.u-v.a-v.b)*v.u)-v.a-3*v.b*v.u-v.b+v.u) _ zero
  · intro turn
    apply pos_of_mul_pos_right (a:=2*(1+r*v.u)*(r^3*v.u^2+3*r^2*v.u^2+3*r*v.u+1)) _ (by positivity)
    rw [show (2*(1+r*v.u)*(r^3*v.u^2+3*r^2*v.u^2+3*r*v.u+1)) *
        (3*r*((1-v.a)*v.u^2)+2*(v.u-v.a-v.b)*v.u) = 6*r*v.u^2*(1-v.u)*(1+r*v.u)^2 by
      simp only [N₁,D,F,A] at zero
      linear_combination (-3*v.u^2*(2*r^2*v.u+3*r*v.u+r+2)) * zero +
        (v.u*(4*r^3*v.u^2+9*r^2*v.u^2+3*r^2*v.u+12*r*v.u+4)) * turn]
    positivity
  intro δ
  simp only [N₁,D,F,A]
  ring

theorem N₂_rise (s : v.regular r) (zero : v.N₂ r = 0) :
    ∃ᶠ t in 𝓝 r, 0 < v.N₂ t := by
  have up := s.1.1
  have r₀ := s.2.1
  have gap := sub_pos.mpr s.1.2
  apply cubic_rise (k:=-2*v.a*v.u)
    (c:=3*r*(-2*v.a*v.u)+v.u-3*v.a*v.u-v.a-v.b)
    (l:=3*r^2*(-2*v.a*v.u)+2*r*(v.u-3*v.a*v.u-v.a-v.b)-2*v.a-2*v.b+2*v.u) _ zero
  · intro turn
    apply pos_of_mul_pos_right (a:=2*(1+r)*(r^3*v.u+3*r^2*v.u+3*r*v.u+1)) _ (by positivity)
    rw [show (2*(1+r)*(r^3*v.u+3*r^2*v.u+3*r*v.u+1)) *
        (3*r*(-2*v.a*v.u)+v.u-3*v.a*v.u-v.a-v.b) = 6*v.u*(1+r)^2*(1-v.u) by
      simp only [N₂,D,F,A] at zero
      linear_combination (-6*v.u*(1+r)^2) * zero +
        (4*r^3*v.u+12*r^2*v.u+12*r*v.u+3*v.u+1) * turn]
    positivity
  intro δ
  simp only [N₂,D,F,A]
  ring

theorem E₁_rise (s : v.regular r) (zero : v.E₁ r = 0) :
    ∃ᶠ t in 𝓝 r, 0 < v.E₁ t := by
  have up := s.1.1
  have r₀ := s.2.1
  apply cubic_rise (k:=0)
    (c:=v.a*v.u)
    (l:=2*r*v.a*v.u+v.a+v.b-v.u) _ zero
  · intro turn
    apply pos_of_mul_pos_right (a:=r^2*v.u+4*r*v.u+2) _ (by positivity)
    rw [show (r^2*v.u+4*r*v.u+2) *
        (v.a*v.u) = 2*v.u^2 by
      simp only [E₁,D,A] at zero
      linear_combination (-v.u) * zero +
        (v.u*(r+2)) * turn]
    positivity
  intro δ
  simp only [E₁,D,A]
  ring

theorem E₂_rise (s : v.regular r) (zero : v.E₂ r = 0) :
    ∃ᶠ t in 𝓝 r, 0 < v.E₂ t := by
  have up := s.1.1
  have r₀ := s.2.1
  apply cubic_rise (k:=0)
    (c:=2*v.a*v.u)
    (l:=4*r*v.a*v.u+v.a+v.b-v.u) _ zero
  · intro turn
    apply pos_of_mul_pos_right (a:=2*r^2*v.u+4*r*v.u+1) _ (by positivity)
    rw [show (2*r^2*v.u+4*r*v.u+1) *
        (2*v.a*v.u) = 2*v.u^2 by
      simp only [E₂,D,A] at zero
      linear_combination (-2*v.u) * zero +
        (2*v.u*(r+1)) * turn]
    positivity
  intro δ
  simp only [E₂,D,A]
  ring

end Ratio

end TriangleRegions
