module
public import LocalParameterBox.Defs
public section
noncomputable section
namespace LocalParameterBox
open Set Filter
open scoped Topology

theorem chart_identity (s : Plane) (σ q : V) (hq : ∀ i, 0 ≤ q i) :
    chart q ∈ simplex ∧ 0 < mass (chart q) ∧
    val (change σ s) (chart q) = mass (chart q) * val s (signed σ q) := by
  have hsum : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun i _ => hq i)
  have hden : 0 < 1+∑ i, q i := by linarith
  have ht : mass (chart q) = 1/(1+∑ i, q i) := by
    simp only [mass,chart,← Finset.sum_div]
    field_simp
    ring
  refine ⟨⟨fun i => div_nonneg (hq i) hden.le,?_⟩,?_,?_⟩
  · have := (show 0 < mass (chart q) by rw [ht]; positivity)
    change 0 < 1 - ∑ i, chart q i at this
    linarith
  · rw [ht]; positivity
  · rw [ht]
    simp [val,dot,chart,change,signed,Fin.sum_univ_succ] at *
    field_simp <;> ring

theorem chart_inverse (z : V) (hz : z ∈ simplex) (ht : 0 < mass z) :
    (∀ i, 0 ≤ z i / mass z) ∧ chart (fun i => z i / mass z) = z := by
  refine ⟨fun i => div_nonneg (hz.1 i) ht.le,?_⟩
  funext i
  simp only [chart,← Finset.sum_div]
  unfold mass at *
  field_simp <;> ring

theorem chart_ties (A : Finset Plane) (σ q : V) (hq : ∀ i, 0 ≤ q i) (s : Plane)
    (hs : s ∈ A) : optimal A s (signed σ q) ↔
      optimal (A.image (change σ)) (change σ s) (chart q) := by
  obtain ⟨_,ht,he⟩ := chart_identity s σ q hq
  constructor
  · intro h
    refine ⟨Finset.mem_image_of_mem _ hs,?_⟩
    intro t hmem
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hmem
    rw [(chart_identity u σ q hq).2.2,he]
    exact mul_le_mul_of_nonneg_left (h.2 u hu) ht.le
  · intro h
    refine ⟨hs,?_⟩
    intro t hmem
    have hh := h.2 (change σ t) (Finset.mem_image_of_mem _ hmem)
    rw [(chart_identity t σ q hq).2.2,he] at hh
    exact (mul_le_mul_iff_right₀ ht).mp hh

end LocalParameterBox
