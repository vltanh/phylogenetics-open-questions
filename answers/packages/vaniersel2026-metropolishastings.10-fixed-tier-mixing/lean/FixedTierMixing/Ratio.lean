module

public import FixedTierMixing.Peaks
public import FixedTierMixing.BoundDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `thm:ratio` -/
theorem ratio_obstruction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Q : Kernel V) (q : Markov Q) (missing : ∀ x, ∃ y, x ≠ y ∧ Q y x = 0)
    (G : ℝ) (hg : 1 ≤ G) :
    ∃ (μ : V → ℝ) (lo : ℝ) (x : V), 0 < lo ∧ boundedLaw μ lo (G*lo) ∧
      ∀ t : ℕ, 8 * (t : ℝ) ≤ G → (3 : ℝ)/8 ≤ tv (metropolis Q μ) μ t x := by
  have avg : ∑ x, ∑ z, Q z x ≤ ∑ _x : V, (1 : ℝ) := by
    rw [sum_comm]
    simp only [q.rows, le_refl]
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le univ_nonempty avg
  obtain ⟨y, ne, miss⟩ := missing x
  have hp : 0 < G := by linarith
  let w := fun z : V => if z = x ∨ z = y then G else 1
  have hw (z) : 1 ≤ w z ∧ w z ≤ G := by unfold w; split <;> simp [hg]
  let Z := ∑ z, w z
  have hZ : G + G ≤ Z := by
    have h := sum_le_univ_sum_of_nonneg (s:=({x,y} : Finset V)) (f:=w)
      (fun z => zero_le_one.trans (hw z).1)
    change (∑ z ∈ ({x,y} : Finset V), w z) ≤ Z at h
    simpa [ne,w] using h
  have hz : 0 < Z := by linarith
  let μ := fun z => w z / Z
  have pos (z) : 0 < μ z := div_pos (zero_lt_one.trans_le (hw z).1) hz
  have eq : ∑ z, μ z = 1 := by
    unfold μ
    rw [← sum_div]
    exact div_self hz.ne'
  have peak : μ x = G / Z := by simp [μ,w]
  have half : μ x ≤ 1 / 2 := by rw [peak, div_le_iff₀ hz]; linarith
  refine ⟨μ,1/Z,x,by positivity,⟨eq,fun v => ?_⟩,?_⟩
  · rw [← mul_div_assoc, mul_one]
    exact ⟨div_le_div_of_nonneg_right (hw v).1 hz.le,div_le_div_of_nonneg_right (hw v).2 hz.le⟩
  have cap : (∑ z ∈ univ.erase x, μ z * Q z x) / μ x ≤ 1 / G := by
    rw [div_le_iff₀ (pos x)]
    have bound (z) (h : z ∈ univ.erase x) : μ z * Q z x = (1/Z) * Q z x := by
      by_cases hy : z = y
      · simp [hy,miss]
      simp [μ,w,hy,(mem_erase.mp h).1]
    rw [sum_congr rfl bound,← mul_sum,peak,show 1/G * (G/Z) = 1/Z by field_simp]
    have ht := sum_le_univ_sum_of_nonneg (s := univ.erase x) (f := fun z => Q z x)
      (fun z => q.pos z x)
    exact mul_le_of_le_one_right (by positivity) (ht.trans hx)
  intro t ht
  refine le_trans ?_ (mh_bottleneck Q q μ pos eq x t)
  have h : (t : ℝ) * (1 / G) ≤ 1 / 8 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hp]
    linarith
  linarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) t)]

end FixedTierMixing.Proof
