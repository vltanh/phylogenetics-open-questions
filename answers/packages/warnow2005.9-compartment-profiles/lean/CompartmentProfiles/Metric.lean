module
public import CompartmentProfiles.Defs

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

lemma min_at {A R : Type} [Fintype A] [Nonempty A] [LinearOrder R] (f : A → R) :
    ∃ a, finiteMinimum f = f a := by
  obtain ⟨a,_,he⟩ := exists_mem_eq_inf' univ_nonempty f
  exact ⟨a,he⟩

lemma min_le_at {A R : Type} [Fintype A] [Nonempty A] [LinearOrder R] (f : A → R) (a : A) :
    finiteMinimum f ≤ f a := inf'_le f (mem_univ a)

lemma le_min_at {A R : Type} [Fintype A] [Nonempty A] [LinearOrder R] (f : A → R)
    {b : R} (h : ∀ a, b ≤ f a) : b ≤ finiteMinimum f :=
  le_inf' _ f fun a _ => h a

lemma mem_rootSet {A R : Type} [Fintype A] [Nonempty A] [LinearOrder R] (f : A → R) (a : A) :
    a ∈ rootSet f ↔ f a = finiteMinimum f := by simp [rootSet]

lemma setDist_nn {A : Type} [MetricSpace A] {S : Finset A} (hS : S.Nonempty) (p : A) :
    0 ≤ setDistance S hS p := le_inf' _ _ fun _ _ => dist_nonneg

lemma setDist_zero {A : Type} [MetricSpace A] {S : Finset A} (hS : S.Nonempty) (p : A) :
    setDistance S hS p = 0 ↔ p ∈ S := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := exists_mem_eq_inf' hS (dist p)
    exact (dist_eq_zero.mp (he.symm.trans h)) ▸ hq
  · intro hp
    exact le_antisymm ((inf'_le _ hp).trans_eq (dist_self p)) (setDist_nn hS p)

lemma message_low {A : Type} [Fintype A] [Nonempty A] [MetricSpace A] (f : A → ℝ) (p : A) :
    finiteMinimum f ≤ metricMessage f p :=
  le_min_at _ fun r => (min_le_at f r).trans (le_add_of_nonneg_right dist_nonneg)

lemma message_up {A : Type} [Fintype A] [Nonempty A] [MetricSpace A] (f : A → ℝ) (p : A) :
    metricMessage f p ≤ f p :=
  (min_le_at (fun r => f r + dist p r) p).trans_eq (by simp)

/-- `metric` Characterization of exact metric terminals. -/
theorem metric_placeholder_iff {A : Type} [Fintype A] [Nonempty A] [MetricSpace A]
    (cost : A → ℝ) (S : Finset A) (hS : S.Nonempty) (c : ℝ) :
    (∀ p, metricMessage cost p = c + setDistance S hS p) ↔
      c = finiteMinimum cost ∧ S = rootSet cost ∧
      ∀ r, setDistance S hS r ≤ cost r - c := by
  constructor
  · intro h
    have hcost (p) := message_up cost p
    have hc : c = finiteMinimum cost := by
      obtain ⟨q,hq⟩ := hS.exists_mem
      have he := h q
      rw [(setDist_zero hS q).mpr hq,add_zero] at he
      refine le_antisymm (le_min_at _ fun p => ?_) ((message_low cost q).trans_eq he)
      exact (le_add_of_nonneg_right (setDist_nn hS p)).trans ((h p).symm.le.trans (hcost p))
    refine ⟨hc,?_,fun r => by linarith [h r,hcost r]⟩
    ext p
    rw [mem_rootSet,← hc]
    constructor
    · intro hp
      obtain ⟨q,hq⟩ := min_at (fun q => cost q + dist p q)
      have he : metricMessage cost p = c := by rw [h,(setDist_zero hS p).mpr hp,add_zero]
      change metricMessage cost p = cost q + dist p q at hq
      have hzero : dist p q = 0 := by linarith [min_le_at cost q,dist_nonneg (x := p) (y := q)]
      rw [hzero,add_zero] at hq
      rw [dist_eq_zero.mp hzero,← hq,he]
    · intro hp
      exact (setDist_zero hS p).mp (by linarith [setDist_nn hS p,h p,hcost p])
  · rintro ⟨hc,hs,hpen⟩ p
    obtain ⟨q,hq,he⟩ := exists_mem_eq_inf' hS (dist p)
    have hq' := (mem_rootSet cost q).mp (hs ▸ hq)
    refine le_antisymm ((min_le_at (fun r => cost r + dist p r) q).trans_eq ?_)
      (le_min_at _ fun r => ?_)
    · unfold setDistance
      rw [he,hq',hc]
    · obtain ⟨u,hu,hru⟩ := exists_mem_eq_inf' hS (dist r)
      have h1 : setDistance S hS p ≤ dist p u := inf'_le (dist p) hu
      have h2 : setDistance S hS r = dist r u := hru
      linarith [hpen r,dist_triangle p r u]

/-- `metric` Unit costs preserve the full set of optimal root states. -/
theorem unit_root_set_exact {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (cost : A → ℕ) (p : A) :
    finiteMinimum (fun r => cost r + unitChange p r) =
      finiteMinimum cost + (if p ∈ rootSet cost then 0 else 1) := by
  obtain ⟨q,hq⟩ := min_at cost
  apply le_antisymm
  · split
    · rename_i h
      exact (min_le_at _ p).trans_eq (by simp [unitChange,(mem_rootSet cost p).mp h])
    · exact (min_le_at _ q).trans (by rw [hq]; unfold unitChange; split <;> omega)
  · apply le_min_at
    intro r
    have h := min_le_at cost r
    classical
    simp only [mem_rootSet]
    by_cases hp : p = r
    · subst r; simp only [unitChange,ite_true]; split <;> omega
    · simp only [unitChange,ite_eq_right hp]; split <;> omega

end CompartmentProfilesProof
