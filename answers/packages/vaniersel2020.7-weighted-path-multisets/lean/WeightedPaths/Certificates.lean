module

public import WeightedPaths.Defs

@[expose] public noncomputable section

namespace WeightedPaths

open scoped Classical BigOperators

private theorem theta_reaches_hub (a : ℕ) (ha : a < 8) :
    Relation.ReflTransGen (adj first.graph) a 3 := by
  have h5 : Relation.ReflTransGen (adj first.graph) 5 3 :=
    Relation.ReflTransGen.single (by decide)
  have h6 : Relation.ReflTransGen (adj first.graph) 6 3 :=
    (Relation.ReflTransGen.single (by decide : adj first.graph 6 5)).trans h5
  have h7 : Relation.ReflTransGen (adj first.graph) 7 3 :=
    Relation.ReflTransGen.single (by decide)
  interval_cases a
  · exact (Relation.ReflTransGen.single (by decide : adj first.graph 0 5)).trans h5
  · exact (Relation.ReflTransGen.single (by decide : adj first.graph 1 6)).trans h6
  · exact (Relation.ReflTransGen.single (by decide : adj first.graph 2 7)).trans h7
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by decide)
  · exact h5
  · exact h6
  · exact h7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem theta_network (w : WeightVector) :
    binary (theta w).graph ∧ bounded (theta w).graph 2 := by
  change binary first.graph ∧ bounded first.graph 2
  refine ⟨⟨by decide, Fin.val_injective, by decide, by decide, by decide, ?_, by decide⟩, ?_⟩
  · intro a ha b hb
    have ha' : a < 8 := Finset.mem_range.mp ha
    have hb' : b < 8 := Finset.mem_range.mp hb
    have adjSymm (u v : ℕ) (h : adj first.graph u v) : adj first.graph v u := h.symm
    have reversePath {u v} (h : Relation.ReflTransGen (adj first.graph) u v) :
        Relation.ReflTransGen (adj first.graph) v u := by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact (Relation.ReflTransGen.single (adjSymm _ _ hstep)).trans ih
    exact (theta_reaches_hub a ha').trans (reversePath (theta_reaches_hub b hb'))
  · have subrank : ∀ B ∈ first.graph.verts.powerset, blockRank first.graph B ≤ 2 := by
      decide +kernel
    intro a _
    apply subrank
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)

theorem witness_costs : cost first = 39 ∧ cost second = 39 := by
  norm_num [cost, first, second, theta, Finset.sum_insert]

theorem witness_positive : positive first ∧ positive second := by
  constructor <;> intro e he <;>
    simp only [first, second, theta, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem witness_distinct : ¬ weightedIso first second := by
  rintro ⟨f, _, himage, _, hlabel, hadj, hweights⟩
  have h0 : f 0 = 0 := hlabel 0
  have h5v : 5 ∈ first.graph.verts := by decide
  have h0v : 0 ∈ first.graph.verts := by decide
  have h5adj : adj first.graph 0 5 := by decide
  have h : adj second.graph 0 (f 5) := h0 ▸ (hadj 0 h0v 5 h5v).mp h5adj
  have hf5 : f 5 = 5 := by
    simpa [adj, second, theta, Prod.mk.injEq] using h
  have e : (0,5) ∈ first.graph.edges := by decide
  have hw := hweights (0,5) e
  rw [h0, hf5] at hw
  norm_num [first, second, value, theta] at hw

theorem face_support {m : ℕ} (S : Finset (Fin m → ℝ)) (hn : S.Nonempty)
    (hv : ∀ v ∈ S, ∀ i, 0 ≤ v i) :
    (∀ i, ∃ v ∈ S, 0 < v i) ↔
    ∃ w : (Fin m → ℝ) → ℝ, (∀ v ∈ S, 0 ≤ w v) ∧
      (∑ v ∈ S, w v) = 1 ∧ ∀ i, 0 < ∑ v ∈ S, w v*v i := by
  constructor
  · intro h
    have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hn
    refine ⟨fun _ => (S.card : ℝ)⁻¹, fun _ _ => by positivity, ?_, ?_⟩
    · simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hcard]
    · intro i
      obtain ⟨v, hvs, hp⟩ := h i
      apply Finset.sum_pos' (fun u hu => mul_nonneg (by positivity) (hv u hu i))
      exact ⟨v,hvs,mul_pos (by positivity) hp⟩
  · rintro ⟨w, hw, _, h⟩ i
    by_contra! hzero
    have he (v : Fin m → ℝ) (hmem : v ∈ S) : v i = 0 :=
      le_antisymm (hzero v hmem) (hv v hmem i)
    have hs : ∑ v ∈ S, w v * v i = 0 := Finset.sum_eq_zero fun v hmem => by simp [he v hmem]
    simpa [hs] using h i

end WeightedPaths
