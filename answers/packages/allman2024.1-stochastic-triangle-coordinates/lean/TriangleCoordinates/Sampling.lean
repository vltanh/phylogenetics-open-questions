module

public import TriangleCoordinates.PolynomialTests
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace TriangleCoordinates

noncomputable section

open Polynomial

theorem neighbouring_cuts (s : Finset ℝ) (l r x : ℝ)
    (hl : l ∈ s) (hr : r ∈ s) (hx : x ∉ s) (hb : l < x ∧ x < r) :
    ∃ a b, adjacent s a b ∧ l ≤ a ∧ a < x ∧ x < b ∧ b ≤ r := by
  let below := s.filter (fun t => t < x)
  let above := s.filter (fun t => x < t)
  have h₁ : l ∈ below := Finset.mem_filter.mpr ⟨hl,hb.1⟩
  have h₂ : r ∈ above := Finset.mem_filter.mpr ⟨hr,hb.2⟩
  let a := below.max' ⟨l,h₁⟩
  let b := above.min' ⟨r,h₂⟩
  have ha : a ∈ below := below.max'_mem _
  have hc : b ∈ above := above.min'_mem _
  obtain ⟨has,hax⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbs,hxb⟩ := Finset.mem_filter.mp hc
  refine ⟨a,b,⟨has,hbs,hax.trans hxb,?_⟩,below.le_max' _ h₁,hax,hxb,above.min'_le _ h₂⟩
  intro y hy hy' hy''
  rcases lt_trichotomy y x with h|rfl|h
  · exact hy.not_ge (below.le_max' y (Finset.mem_filter.mpr ⟨hy'',h⟩))
  · exact hx hy''
  · exact hy'.not_ge (above.min'_le y (Finset.mem_filter.mpr ⟨hy'',h⟩))

theorem signs_in_cell (o : Coordinates) (p : Polynomial ℝ)
    (hp : p ∈ strictTests o ++ weakTests o) (a b x y : ℝ)
    (hc : adjacent (cuts o) a b) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    (0 < p.eval x → 0 < p.eval y) ∧ (0 ≤ p.eval x → 0 ≤ p.eval y) := by
  have hz (hn : p ≠ 0) (hu : p.eval y ≤ 0) (hv : 0 ≤ p.eval x) : False := by
    obtain ⟨z,hz,he⟩ :=
      isPreconnected_Ioo.intermediate_value hy hx p.continuousOn ⟨hu,hv⟩
    have hr := root_mem p _ hp hn z he
    exact hc.2.2.2 z hz.1 hz.2 (by simp [cuts,hr])
  constructor
  · intro h
    have hn : p ≠ 0 := by rintro rfl; simp at h
    exact lt_of_not_ge (fun h' => hz hn h' h.le)
  · intro h
    by_cases hn : p = 0
    · simp [hn]
    · exact le_of_not_gt (fun h' => hz hn h'.le h)

theorem finite_witness (o : Coordinates) (ho : Basic o) :
    (∃ x, Feasible o x) ↔ ∃ x ∈ samples (cuts o), Feasible o x := by
  constructor
  · classical
    rintro ⟨x,hx⟩
    by_cases he : x ∈ cuts o
    · exact ⟨x,Finset.mem_union_left _ he,hx⟩
    obtain ⟨hl,hr,hs,hw⟩ := (root_tests o ho x).mp hx
    obtain ⟨a,b,hc,ha,hax,hxb,hb⟩ := neighbouring_cuts (cuts o)
      (delta o/(1-o.c)) (1-o.d) x (by simp [cuts]) (by simp [cuts]) he ⟨hl,hr⟩
    let y := (a+b)/2
    have hy : y ∈ Set.Ioo a b := ⟨by unfold y; linarith,by unfold y; linarith⟩
    refine ⟨y,?_,(root_tests o ho y).mpr
      ⟨ha.trans_lt hy.1,hy.2.trans_le hb,?_,?_⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hc.1,hc.2.1⟩,hc⟩,rfl⟩
    · intro p hp
      exact (signs_in_cell o p (List.mem_append_left _ hp) a b x y hc ⟨hax,hxb⟩ hy).1 (hs p hp)
    · intro p hp
      exact (signs_in_cell o p (List.mem_append_right _ hp) a b x y hc ⟨hax,hxb⟩ hy).2 (hw p hp)
  · rintro ⟨x,_,hx⟩
    exact ⟨x,hx⟩

theorem finite_image (o : Coordinates) :
    (∃ p, Stochastic p ∧ observe p = o) ↔
      Basic o ∧ ∃ r ∈ samples (cuts o), Feasible o r := by
  rw [stochastic_image]
  exact and_congr_right (finite_witness o)

end

end TriangleCoordinates
