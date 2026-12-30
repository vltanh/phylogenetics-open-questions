module

public import SpectralRecovery.Mixing

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History Hybrid

variable {E : Type*} [Fintype E]

namespace Dated

variable (G : Dated E)

theorem newborn (i : E) (t : ℝ) (hi : G.birth i = t) :
    (G.records i).mass t = G.post t i i := by
  unfold ExpEdge.mass records edgeFromBirth
  dsimp only
  rw [boundary_mass_from_amplitude _ _ _ _ (G.positive i).ne',hi]
  simp

theorem retired (i : E) (t : ℝ) (ht : 0 < t) (hi : G.death i = some t) :
    (G.records i).mass t = G.pre t ht i i := by
  have hp := G.in_live t ht (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
  have h := G.persist_step t ht i (G.persists _ (G.prev_nonneg t ht) i hp)
  unfold ExpEdge.mass records edgeFromBirth
  dsimp only
  rw [boundary_mass_from_amplitude _ _ _ _ (G.positive i).ne']
  exact (persistent_diagonal _ _ _ _ _ _ h).symm

theorem jump_value (t : ℝ) (ht : 0 < t) :
    jumpMass G.records t = (∑ i ∈ newEdges G.birth t, G.post t i i) -
      ∑ i ∈ oldEdges G.death t, G.pre t ht i i := by
  rw [newEdges,oldEdges,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : (G.records i).jump t *
      (Real.exp (-(G.records i).rate*t) / (G.records i).rate) =
      (if G.birth i = t then (G.records i).mass t else 0) -
      (if G.death i = some t then (G.records i).mass t else 0) := by
    unfold ExpEdge.jump ExpEdge.mass massAt
    change ((if G.birth i = t then _ else _) - (if G.death i = some t then _ else _)) * _ = _
    split_ifs <;> ring
  rw [h]
  congr 1
  · split
    · exact G.newborn i t ‹_›
    rfl
  split
  · exact G.retired i t ht ‹_›
  rfl

theorem step_jump (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth) :
    jumpMass G.records t = (∑ i ∈ (G.event t).outputs, G.post t i i) -
      ∑ i ∈ (G.event t).inputs, G.pre t ht i i := by
  rw [G.outputs t ha ht,G.inputs t ha ht,G.jump_value t ht]

theorem pair_factors (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (c l r : E) (γ ρ : ℝ) (he : G.event t = .split c l r γ ρ) :
    G.post t l l = G.pre t ht c c * leftMass γ ρ ∧
    G.post t r r = G.pre t ht c c * rightMass γ ρ ∧ 0 < G.pre t ht c c := by
  have hi := G.event_ins t ht ha
  have ho := G.event_outs t ht ha
  have hv := G.valid t ha ht
  rw [he] at hi ho hv
  have hc := hi (show c ∈ (Event.split c l r γ ρ).inputs by simp [Event.inputs])
  have hp := G.evolved_pre t ht
  obtain ⟨hl,hr⟩ := evolved_hybrid_diagonals _ _ _ _ hp c l r γ ρ hc
    (ho l (by simp [Event.outputs])) (ho r (by simp [Event.outputs])) hv.1
  rw [G.event_post t ht ha,he]
  exact ⟨hl,hr,(evolved_invariants _ _ _ _ hp).2.2 c hc⟩

/-- `lem:jump` A hybrid loses exactly the mass routed to opposite parents. -/
theorem split_jump (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (c l r : E) (γ ρ : ℝ) (he : G.event t = .split c l r γ ρ) :
    jumpMass G.records t = -(2 * G.pre t ht c c * crossMass γ ρ) := by
  obtain ⟨hl,hr,_⟩ := G.pair_factors t ht ha c l r γ ρ he
  have hv := G.valid t ha ht
  rw [he] at hv
  rw [G.step_jump t ht ha,he]
  simp [Event.inputs,Event.outputs,hv.1,hl,hr]
  linear_combination G.pre t ht c c * joint_normalized γ ρ

end Dated

theorem merge_diagonal (S C : Finset E) (p : E) (P : PairState E)
    (hf : p ∉ S) (hs : Supported S P) :
    push P (mergeKernel C p) p p = ∑ i ∈ C, ∑ j ∈ C, P i j := by
  unfold push
  rw [show (∑ i ∈ C, ∑ j ∈ C, P i j) =
      ∑ i : E, if i ∈ C then ∑ j : E, if j ∈ C then P i j else 0 else 0 by
      simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ C
  · rw [ite_eq_left hi]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ C
    · simp [mergeKernel,mergeRoute,hi,hj]
    by_cases hjp : j = p
    · subst j
      simp [hs i p (Or.inr hf)]
    simp [mergeKernel,mergeRoute,hi,hj,Ne.symm hjp]
  rw [ite_eq_right hi]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hip : i = p
  · subst i
    simp [hs p j (Or.inl hf)]
  simp [mergeKernel,mergeRoute,hi,Ne.symm hip]

namespace Dated

variable (G : Dated E)

/-- `lem:jump` The diagonal gain at a join is its incoming off-diagonal mass. -/
theorem join_jump (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (C : Finset E) (p : E) (he : G.event t = .join C p) :
    jumpMass G.records t = (∑ i ∈ C, ∑ j ∈ C, G.pre t ht i j) -
      ∑ i ∈ C, G.pre t ht i i := by
  have ho := G.event_outs t ht ha
  rw [he] at ho
  rw [G.step_jump t ht ha,he,G.event_post t ht ha,he]
  simp only [Event.inputs,Event.outputs,Event.route,Finset.sum_singleton]
  rw [merge_diagonal _ _ _ _ (ho p (by simp [Event.outputs]))
    (evolved_invariants _ _ _ _ (G.evolved_pre t ht)).2.1]

end Dated

end
end SpectralRecovery
