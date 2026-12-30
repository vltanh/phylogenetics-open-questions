module

public import SpectralRecovery.Chronology

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History MeasureTheory

variable {E : Type*} [Fintype E]

theorem Event.transition (a : Event E) (k : E → ℝ) (h : E) (S : Finset E) (P : PairState E)
    (hp : Evolved k h S P) (ha : a.Good) (hi : a.inputs ⊆ S)
    (ho : ∀ i ∈ a.outputs, i ∉ S) :
    Evolved k h ((S \ a.inputs) ∪ a.outputs) (push P a.route) := by
  have hs := (evolved_invariants k h S P hp).2.1
  cases a with
  | split c l r γ ρ =>
      obtain ⟨hlr,hγ,hγ',hρ,hρ'⟩ := ha
      have run := Evolved.branch S P c l r γ ρ hp (hi (by simp [inputs]))
        (ho l (by simp [outputs])) (ho r (by simp [outputs])) hlr hγ hγ' hρ hρ'
      rw [split_mask_is_identity S P c l r γ ρ hs] at run
      exact run
  | join C p =>
      have run := Evolved.join S C P p hp ha hi (ho p (by simp [outputs]))
      rw [merge_mask_is_identity S C P p hs] at run
      exact run

theorem Event.unchanged (a : Event E) (k : E → ℝ) (i : E) (s t : ℝ)
    (B P : PairState E) (hp : Persists k i s B t P) (hin : i ∉ a.inputs)
    (hout : i ∉ a.outputs) :
    Persists k i s B t (push P a.route) := by
  cases a with
  | split c l r γ ρ =>
      simp only [inputs, Finset.mem_singleton] at hin
      simp only [outputs, Finset.mem_insert, Finset.mem_singleton, not_or] at hout
      exact Persists.split t P c l r γ ρ hp hin hout.1 hout.2
  | join C p =>
      exact Persists.merge t P C p hp hin (by simpa [outputs] using hout)

namespace Dated

variable (G : Dated E)

theorem event_ins (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth) :
    (G.event t).inputs ⊆ G.live (G.prev t ht) := by
  rw [G.inputs t ha ht]
  exact G.in_live t ht

theorem event_outs (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth) :
    ∀ i ∈ (G.event t).outputs, i ∉ G.live (G.prev t ht) := by
  rw [G.outputs t ha ht]
  exact G.out_fresh t ht

theorem event_live (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth) :
    G.live t = (G.live (G.prev t ht) \ (G.event t).inputs) ∪ (G.event t).outputs := by
  rw [G.inputs t ha ht, G.outputs t ha ht]
  exact G.live_update t ht

theorem event_post (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth) :
    G.post t = push (G.pre t ht) (G.event t).route := by
  rw [G.advance t ht, step, ite_eq_left ha]

/-- `lem:run` The chronological computation reaches a valid ordered pair state. -/
theorem evolved (t : ℝ) (ht : 0 ≤ t) :
    Evolved G.rate G.leaf (G.live t) (G.post t) := by
  refine G.chronological_induction
    (fun u => Evolved G.rate G.leaf (G.live u) (G.post u)) ?_ ?_ t ht
  · rw [G.seed, G.seed_live]
    exact .seed
  intro u hu ih
  have hp : Evolved G.rate G.leaf (G.live (G.prev u hu)) (G.pre u hu) :=
    .flow _ _ _ ih (sub_pos.mpr (G.past_prev u hu).2)
  by_cases ha : u ∈ ages G.birth
  · rw [G.event_post u hu ha, G.event_live u hu ha]
    exact (G.event u).transition _ _ _ _ hp (G.valid u ha hu)
      (G.event_ins u hu ha) (G.event_outs u hu ha)
  rw [G.live_unchanged u hu ha, G.advance u hu, step, ite_eq_right ha]
  exact hp

theorem evolved_pre (t : ℝ) (ht : 0 < t) :
    Evolved G.rate G.leaf (G.live (G.prev t ht)) (G.pre t ht) :=
  .flow _ _ _ (G.evolved _ (G.prev_nonneg t ht)) (sub_pos.mpr (G.past_prev t ht).2)

theorem persist_step (t : ℝ) (ht : 0 < t) (i : E)
    (hp : Persists G.rate i (G.birth i) (G.post (G.birth i)) (G.prev t ht)
      (G.post (G.prev t ht))) :
    Persists G.rate i (G.birth i) (G.post (G.birth i)) t (G.pre t ht) := by
  have h := Persists.flow _ (t - G.prev t ht) _ hp (sub_nonneg.mpr (G.past_prev t ht).2.le)
  rw [add_sub_cancel] at h
  exact h

/-- `lem:run` A live edge's entire intervening history is generated from the graph and its routing parameters. -/
theorem persists (t : ℝ) (ht : 0 ≤ t) (i : E) (hi : i ∈ G.live t) :
    Persists G.rate i (G.birth i) (G.post (G.birth i)) t (G.post t) := by
  refine G.chronological_induction
    (fun u => i ∈ G.live u → Persists G.rate i (G.birth i)
      (G.post (G.birth i)) u (G.post u)) ?_ ?_ t ht hi
  · intro h
    have hb := (Finset.mem_filter.mp h).2.1
    have he := le_antisymm hb (G.start i)
    rw [he]
    exact .born
  intro u hu ih hm
  rw [G.live_update u hu] at hm
  rcases Finset.mem_union.mp hm with h | h
  · obtain ⟨hpre,hn⟩ := Finset.mem_sdiff.mp h
    have hp := G.persist_step u hu i (ih hpre)
    by_cases ha : u ∈ ages G.birth
    · rw [G.event_post u hu ha]
      apply (G.event u).unchanged _ _ _ _ _ _ hp
      · rwa [G.inputs u ha hu]
      exact fun ho => G.event_outs u hu ha i ho hpre
    rw [G.advance u hu, step, ite_eq_right ha]
    exact hp
  rw [(Finset.mem_filter.mp h).2]
  exact .born

theorem record_valid (i : E) : (G.records i).Valid := by
  exact records_from_reachable_births_valid G.rate G.leaf G.birth G.death
    (fun j => G.post (G.birth j)) (fun j => G.live (G.birth j)) G.positive
    (fun j => G.evolved _ (G.start j)) G.live_birth G.duration i

theorem active_live (t : ℝ) (ht : t ∉ ages G.birth) (i : E) :
    (G.records i).Active t ↔ i ∈ G.live t := by
  have h : G.birth i ≠ t := fun eq => ht (eq ▸ G.birth_age i)
  unfold records edgeFromBirth ExpEdge.Active live
  cases hd : G.death i <;> simp [hd, le_iff_lt_or_eq, h]

/-- `lem:run` At event-free ages the chronological state gives the profile density. -/
theorem hazard_density (t : ℝ) (ht : t ∉ ages G.birth) :
    G.hazard t = profileDensity G.records t := by
  have hn : t ≠ 0 := fun eq => ht (eq.symm ▸ G.zero_age)
  rcases lt_or_gt_of_ne hn with h | h
  · rw [hazard, ite_eq_right h.not_gt, profile_zero_neg _ G.start h]
  rw [hazard, ite_eq_left h]
  apply density_from_actual_histories
  · intro i hi
    exact G.persists t h.le i ((G.active_live t ht i).mp hi)
  intro i hi
  have hs := (evolved_invariants _ _ _ _ (G.evolved t h.le)).2.1
  exact hs i i (Or.inl (fun hm => hi ((G.active_live t ht i).mpr hm)))

theorem hazard_ae : G.hazard =ᵐ[volume] profileDensity G.records := by
  have hn : ∀ᵐ t ∂volume, t ∉ ages G.birth := by
    rw [ae_iff]
    simp only [not_not]
    exact (ages G.birth).finite_toSet.measure_zero volume
  filter_upwards [hn] with t ht
  exact G.hazard_density t ht

theorem mask_hazard (ν : ℝ) (w : List Bool) :
    maskLaw G.hazard ν w = maskLaw (profileDensity G.records) ν w := by
  apply integral_congr_ae
  filter_upwards [G.hazard_ae] with t ht
  rw [ht]

end Dated

end
end SpectralRecovery
