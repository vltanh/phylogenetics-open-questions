module
public import RandomCFN.Window
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomCFN
open Finset
open scoped Classical

open Filter Topology
variable {X : Type*}

theorem bracket (R W : Set X) (score lo hi : X → ℝ)
    (l : ∀ x, lo x ≤ score x) (h : ∀ x, score x ≤ hi x) :
    ((∃ w ∈ W, ∀ r ∈ R, hi r < lo w) → (∃ w ∈ W, ∀ r ∈ R, score r < score w)) ∧
    ((∃ w ∈ W, ∀ r ∈ R, score r < score w) →
     (∃ w ∈ W, ∀ r ∈ R, w ≠ r ∧ lo r < hi w)) := by
  constructor
  · rintro ⟨w,a,b⟩
    exact ⟨w,a,fun r c => (h r).trans_lt ((b r c).trans_le (l w))⟩
  · rintro ⟨w,a,b⟩
    refine ⟨w,a,fun r c => ⟨?_,(l r).trans_lt ((b r c).trans_le (h w))⟩⟩
    rintro rfl
    exact lt_irrefl _ (b _ c)

theorem winning (R W : Set X) (finite : R.Finite) (score : X → ℝ) (lo hi : ℕ → X → ℝ)
    (l : ∀ x, Tendsto (fun i => lo i x) atTop (𝓝 (score x)))
    (h : ∀ x, Tendsto (fun i => hi i x) atTop (𝓝 (score x)))
    (win : ∃ w ∈ W, ∀ r ∈ R, score r < score w) :
    ∀ᶠ i in atTop, ∃ w ∈ W, ∀ r ∈ R, hi i r < lo i w := by
  obtain ⟨w,a,b⟩ := win
  have e : ∀ᶠ i in atTop, ∀ r ∈ R, hi i r < lo i w :=
    (finite.eventually_all).2 fun r c => (h r).eventually_lt (l w) (b r c)
  exact e.mono fun i z => ⟨w,a,z⟩

theorem losing (R W : Set X) (finite : W.Finite) (score : X → ℝ) (lo hi : ℕ → X → ℝ)
    (l : ∀ x, Tendsto (fun i => lo i x) atTop (𝓝 (score x)))
    (h : ∀ x, Tendsto (fun i => hi i x) atTop (𝓝 (score x)))
    (r : X) (a : r ∈ R) (strict : ∀ w ∈ W, w ≠ r → score w < score r) :
    ∀ᶠ i in atTop, ¬ ∃ w ∈ W, ∀ y ∈ R, w ≠ y ∧ lo i y < hi i w := by
  have e : ∀ᶠ i in atTop, ∀ w ∈ W, w ≠ r → hi i w < lo i r := by
    refine finite.eventually_all.mpr fun w b => ?_
    by_cases z : w = r
    · exact Eventually.of_forall fun _ ne => (ne z).elim
    · exact ((h w).eventually_lt (l r) (strict w b z)).mono fun _ lt _ => lt
  filter_upwards [e] with i g
  rintro ⟨w,b,c⟩
  exact (g w b (c r a).1).not_ge (c r a).2.le

end RandomCFN
