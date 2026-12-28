module

public import StarStickiness.Cone

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

theorem Proofs.tangent_strict (weight : I → ℝ) (data : I → E → ℝ) (C : Finset (Facet E))
    (z : E → ℝ) :
    (∀ d, elementary d → tangent C z d → 0 < finiteScore weight data z d) ↔
      ∀ d, 0 < Radius d → tangent C z d → 0 < finiteScore weight data z d := by
  constructor
  · intro h d hr hd
    obtain ⟨u,he,hu,hl⟩ := Proofs.finite_tests weight data
      ((normalize_coarser hr).tangent hd) (normalize_unit hr)
    rw [finite_norm hr]
    exact mul_pos hr ((h u he hu).trans_le hl)
  exact fun h d he hd => h d (by rw [unit_radius he.1];exact zero_lt_one) hd

theorem sign_aux (weight : I → ℝ) (data : I → E → ℝ) (C : Finset (Facet E))
    (z : E → ℝ) (h : ∀ d, elementary d → tangent C z d →
      0 < finiteScore weight data z d ∨ ∀ i, score z d (data i) = 0)
    (d : E → ℝ) (hd : tangent C z d) (hu : unit d) (h0 : finiteScore weight data z d ≤ 0)
    (i : I) (s : ℝ) : 0 ≤ s * score z d (data i) := by
  let A := finiteScore weight data z
  let B (u : E → ℝ) := score z u (data i)
  let D := {u | elementary u ∧ tangent C z u}
  have hf : D.Finite := elementary_finite.subset fun _ he => he.1
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ D, 0 ≤ A u + t * (s * B u) := by
    refine hf.eventually_all.mpr fun u h' => ?_
    rcases h u h'.1 h'.2 with hh|hh
    · apply Tendsto.eventually_const_le (v := A u) hh
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hs : Continuous (fun t : ℝ => A u + t * (s * B u)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      simpa [ContinuousAt] using hs.continuousAt (x := 0)
    refine Eventually.of_forall fun t => ?_
    simp [A,B,finiteScore,hh]
  obtain ⟨t,ht,ht'⟩ := (small_positive.and hp).exists
  have hA : affinePieces (fun u => A u + t * (s * B u)) := by
    intro a b c r hb hc he
    have h1 : A c = A a + r * (A b - A a) := finite_pieces _ _ _ _ _ _ _ hb hc he
    have h2 : B c = B a + r * (B b - B a) := score_pieces _ _ _ _ _ _ hb hc he
    simp only [h1,h2]
    ring
  obtain ⟨u,he,hc,hl⟩ := hA.elementary_le hu
  have hh := (ht' u ⟨he,hc.tangent hd⟩).trans hl
  exact nonneg_of_mul_nonneg_right (by change 0 ≤ t * (s * B d); linarith [show A d ≤ 0 from h0]) ht

theorem Proofs.tangent_sign (weight : I → ℝ) (data : I → E → ℝ) (C : Finset (Facet E))
    (z : E → ℝ) :
    (∀ d, elementary d → tangent C z d →
      0 < finiteScore weight data z d ∨ ∀ i, score z d (data i) = 0) ↔
    (∀ d, 0 < Radius d → tangent C z d →
      0 < finiteScore weight data z d ∨ ∀ i, score z d (data i) = 0) := by
  constructor
  · intro h d hr hd
    by_cases hh : 0 < finiteScore weight data z d
    · exact Or.inl hh
    rw [finite_norm hr] at hh
    have hl := nonpos_of_mul_nonpos_right (le_of_not_gt hh) hr
    refine Or.inr fun i => ?_
    have hi := sign_aux weight data C z h _ ((normalize_coarser hr).tangent hd)
      (normalize_unit hr) hl i
    rw [score_norm hr]
    have h0 : score z (normalizeDir d) (data i) = 0 := by linarith [hi 1,hi (-1)]
    rw [h0,mul_zero]
  exact fun h d he hd => h d (by rw [unit_radius he.1];exact zero_lt_one) hd


end StarStickinessDraft
