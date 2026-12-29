module

public import MDCAnomaly.Cells
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section
namespace MDCAnomaly

private theorem continuous_axis (m : ℕ) (q : ℝ → ℕ → ℝ) (s t : Tree) (hs : varying m q s) :
    Continuous (fun x => contrast s t (q x)) := by
  obtain ⟨c, hc⟩ := score_spectrum m q s t hs
  have e : (fun x => contrast s t (q x)) =
      (fun x => ∑ i ∈ Finset.range (m+1), c i * x ^ rate i) := funext hc
  rw [e]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_id.pow _)

theorem axis_cells (m : ℕ) (hm : 0 < m) (q : ℝ → ℕ → ℝ)
    (s : Tree) (hs : varying m q s) :
    ∃ Z : Finset ℝ, Z.card ≤ (pool s).card * (m-1) ∧
      ∀ a b, 0 < a → a ≤ b → (∀ x, a ≤ x → x ≤ b → x ∉ Z) →
        ∀ t ∈ pool s, (contrast s t (q a) < 0 ↔ contrast s t (q b) < 0) ∧
          (contrast s t (q a) = 0 ↔ contrast s t (q b) = 0) := by
  obtain ⟨Z, hz, hh⟩ := critical_values m hm q s hs
  refine ⟨Z,hz,?_⟩
  intro a b ha hab hn t ht
  let f := fun x => contrast s t (q x)
  have hc : Continuous f := continuous_axis _ _ _ _ hs
  have he (x : ℝ) (hx : x ∈ Set.Icc a b) (h : f x = 0) :
      ∀ y, f y = 0 := (hh t ht x (ha.trans_le hx.1) (hn x hx.1 hx.2)).mp h
  refine ⟨⟨?_,?_⟩, ⟨fun e => he a ⟨le_rfl,hab⟩ e b, fun e => he b ⟨hab,le_rfl⟩ e a⟩⟩
  · intro h
    by_contra! e
    obtain ⟨x, hx, h0⟩ := intermediate_value_Icc hab hc.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨h.le,e⟩)
    exact h.ne (he x hx h0 a)
  · intro h
    by_contra! e
    obtain ⟨x, hx, h0⟩ := intermediate_value_Icc' hab hc.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f b) (f a) from ⟨h.le,e⟩)
    exact h.ne (he x hx h0 b)

end MDCAnomaly
