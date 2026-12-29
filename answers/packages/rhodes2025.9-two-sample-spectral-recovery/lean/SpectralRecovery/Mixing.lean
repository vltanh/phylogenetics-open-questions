module

public import SpectralRecovery.Balance

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel

variable {E : Type*}

theorem pair_flow (S : Finset E) (P : PairState E) (k : E → ℝ) (t : ℝ)
    (hp : PairPositive S P) : PairPositive S (survive k t P) := by
  intro i hi j hj
  apply mul_pos (hp i hi j hj)
  split
  · exact Real.exp_pos _
  exact one_pos

variable [Fintype E]

theorem pair_transport (S T : Finset E) (P : PairState E) (K : PairKernel E)
    (hn : Nonnegative P) (hp : PairPositive S P) (hk : ∀ i j u v, 0 ≤ K i j u v)
    (hl : ∀ u ∈ T, ∀ v ∈ T, ∃ i ∈ S, ∃ j ∈ S, 0 < K i j u v) :
    PairPositive T (push P K) := by
  intro u hu v hv
  obtain ⟨i,hi,j,hj,h⟩ := hl u hu v hv
  have ht := mul_pos (hp i hi j hj) h
  apply lt_of_lt_of_le ht
  calc
    P i j * K i j u v ≤ ∑ b : E, P i b * K i b u v :=
      Finset.single_le_sum (f := fun b => P i b * K i b u v)
        (fun b _ => mul_nonneg (hn i b) (hk i b u v)) (Finset.mem_univ _)
    _ ≤ push P K u v :=
      Finset.single_le_sum (f := fun a => ∑ b : E, P a b * K a b u v)
        (fun a _ => Finset.sum_nonneg (fun b _ => mul_nonneg (hn a b) (hk a b u v)))
        (Finset.mem_univ _)

theorem pair_join (S C : Finset E) (P : PairState E) (p : E)
    (hn : Nonnegative P) (hp : PairPositive S P) (hc : C.Nonempty) (hsub : C ⊆ S) :
    PairPositive ((S \ C) ∪ {p}) (push P (mergeKernel C p)) := by
  have lift : ∀ u ∈ (S \ C) ∪ {p}, ∃ i ∈ S, 0 < mergeRoute C p i u := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨hs,hc'⟩ := Finset.mem_sdiff.mp h
      exact ⟨u,hs,by simp [mergeRoute,hc']⟩
    obtain ⟨i,hi⟩ := hc
    exact ⟨i,hsub hi,by simp [mergeRoute,hi,Finset.mem_singleton.mp h]⟩
  apply pair_transport S _ _ _ hn hp (merge_kernel_nonnegative C p)
  intro u hu v hv
  obtain ⟨i,hi,h₁⟩ := lift u hu
  obtain ⟨j,hj,h₂⟩ := lift v hv
  exact ⟨i,hi,j,hj,mul_pos h₁ h₂⟩

theorem pair_split (S : Finset E) (P : PairState E) (c l r : E) (γ ρ : ℝ)
    (hn : Nonnegative P) (hp : PairPositive S P) (hc : c ∈ S) (hlr : l ≠ r)
    (hγ : 0 < γ) (hγ' : γ < 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    PairPositive ((S \ {c}) ∪ {l,r}) (push P (splitKernel c l r γ ρ)) := by
  have lift : ∀ u ∈ (S \ {c}) ∪ {l,r}, ∃ i ∈ S,
      0 < splitRoute c l r γ i u ∧ (i = c → u = l ∨ u = r) := by
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨hs,hc'⟩ := Finset.mem_sdiff.mp h
      have hne : u ≠ c := by simpa using hc'
      exact ⟨u,hs,by simp [splitRoute,hne]⟩
    have he : u = l ∨ u = r := by simpa using h
    refine ⟨c,hc,?_,fun _ => he⟩
    rcases he with rfl | rfl
    · simpa [splitRoute] using hγ
    simpa [splitRoute, Ne.symm hlr] using sub_pos.mpr hγ'
  apply pair_transport S _ _ _ hn hp (split_kernel_nonnegative c l r γ ρ hγ.le hγ'.le hρ hρ'.le)
  intro u hu v hv
  obtain ⟨i,hi,h₁,hi'⟩ := lift u hu
  obtain ⟨j,hj,h₂,hj'⟩ := lift v hv
  refine ⟨i,hi,j,hj,?_⟩
  by_cases hb : i = c ∧ j = c
  · rw [splitKernel, ite_eq_left hb]
    have hx : 0 < crossMass γ ρ :=
      mul_pos (mul_pos (sub_pos.mpr hρ') hγ) (sub_pos.mpr hγ')
    obtain ⟨hl,hr⟩ := joint_diagonals_positive γ ρ hγ hγ' hρ
    rcases hi' hb.1 with rfl | rfl <;> rcases hj' hb.2 with rfl | rfl <;>
      simp [splitJoint,hlr,Ne.symm hlr,hl,hr,hx]
  rw [splitKernel,ite_eq_right hb]
  exact mul_pos h₁ h₂

theorem mixed_event (a : Event E) (S : Finset E) (P : PairState E)
    (hn : Nonnegative P) (hp : PairPositive S P) (ha : a.Good) (hm : a.Mixing)
    (hs : a.inputs ⊆ S) :
    PairPositive ((S \ a.inputs) ∪ a.outputs) (push P a.route) := by
  cases a with
  | join C p => exact pair_join S C P p hn hp ha hs
  | split c l r γ ρ =>
      obtain ⟨hlr,hγ,hγ',hρ,_⟩ := ha
      exact pair_split S P c l r γ ρ hn hp (hs (by simp [Event.inputs])) hlr hγ hγ' hρ hm

namespace Dated

variable (G : Dated E)

/-- `lem:mixing` If every hybrid allows siblings to separate, every ordered pair of active populations has strictly positive survival mass. -/
theorem full_support (hm : G.Mixing) (t : ℝ) (ht : 0 ≤ t) :
    PairPositive (G.live t) (G.post t) := by
  refine G.chronological_induction (fun u => PairPositive (G.live u) (G.post u)) ?_ ?_ t ht
  · rw [G.seed, G.seed_live]
    intro i hi j hj
    simp [initial,Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
  intro u hu ih
  have hp : PairPositive (G.live (G.prev u hu)) (G.pre u hu) := pair_flow _ _ _ _ ih
  by_cases ha : u ∈ ages G.birth
  · rw [G.event_post u hu ha,G.event_live u hu ha]
    exact mixed_event (G.event u) _ _ (evolved_invariants _ _ _ _
      (G.evolved_pre u hu)).1 hp (G.valid u ha hu) (hm u ha hu) (G.event_ins u hu ha)
  rw [G.live_unchanged u hu ha,G.advance u hu,step,ite_eq_right ha]
  exact hp

theorem full_support_pre (hm : G.Mixing) (t : ℝ) (ht : 0 < t) :
    PairPositive (G.live (G.prev t ht)) (G.pre t ht) :=
  pair_flow _ _ _ _ (G.full_support hm _ (G.prev_nonneg t ht))

end Dated

end
end SpectralRecovery
