module

public import QuartetBlob.Confidence
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import QuartetBlob.Recovery

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

noncomputable section

open Finset

variable {m : ℕ}

theorem trial_normalized (m : ℕ) (t : ℝ) :
    (∑ sample : Fin m → Bool, trialMass t sample) = 1 := by
  let e := fun (_ : Fin m) (b : Bool) => if b then t else 1-t
  have eq : ∀ x, ∑ b, e x b = 1 := by
    intro x
    simp [e]
  change (∑ sample : Fin m → Bool, ∏ j, e j (sample j)) = 1
  rw [←Fintype.prod_sum e]
  simp only [eq,prod_const_one]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma cycle_proper (c : Gap n) : ∀ e ∈ displayedCycleSplits c, nontrivial e := by
  classical
  intro e he
  obtain ⟨g,_,p⟩ := mem_biUnion.mp he
  exact (mem_filter.mp p).2.1

lemma shifted (hn : 5 ≤ n) :
    displayedCycleSplits (cycleCenter n false) ≠ displayedCycleSplits (cycleCenter n true) := by
  classical
  let z : Gap n := 0
  let y : Gap n := ⟨3,by omega⟩
  have p : nontrivial (z,y) := by
    change 0 < (3:ℕ) ∧ 1 < 3 - (0:ℕ) ∧ (3:ℕ)-0<n-1
    omega
  have key : (z,y) ∈ displayedCycleSplits (cycleCenter n false) := by
    refine mem_biUnion.mpr ⟨z,by simp [cutOptions,cycleCenter,z],?_⟩
    simp [cycleSplits,p]
  intro eq
  rw [eq] at key
  obtain ⟨g,hg,h⟩ := mem_biUnion.mp key
  have e := (mem_filter.mp h).2.2
  simp only [cutOptions,cycleCenter,ite_true,mem_insert,mem_singleton] at hg
  have hv := succ_cases (0 : Gap n)
  have hx := succ_cases (nextGap (0 : Gap n))
  change z = g ∨ y = g at e
  have : y.val = 3 := rfl
  have hz : z = 0 := rfl
  unfold Gap at *
  have lo : (0:Fin n).val = 0 := rfl
  rcases hg with rfl|rfl <;> rcases e with e|e <;> have := congrArg Fin.val e <;> omega

lemma single_risk (est : Estimator n m) (which : Bool) {t : ℝ} (ht : 0 < t) (htu : t < 1)
    (bad : ¬ ValidRows (est (fun _ => cycleSplits (nextGap 0)))
      (displayedCycleSplits (cycleCenter n which))) :
    (1-t)^m ≤ supportRisk est which t := by
  classical
  let cost := fun sample : Fin m → Bool =>
    if ValidRows (est (fun i => treeTrial n which (sample i)))
      (displayedCycleSplits (cycleCenter n which)) then (0:ℝ) else trialMass t sample
  have hz : cost (fun _ => false) = (1-t)^m := by
    unfold cost
    simp [treeTrial,bad,trialMass]
  rw [←hz]
  apply single_le_sum (f:=cost) _ (mem_univ _)
  intro sample _
  unfold cost trialMass
  split
  · exact le_rfl
  apply prod_nonneg
  intro i _
  split <;> linarith

theorem no_uniform_recovery (hn : 5 ≤ n) (est : Estimator n m) (t : ℝ)
    (ht : 0 < t) (htu : t < 1) : ∃ which, (1-t)^m ≤ supportRisk est which t := by
  let q := est (fun _ => cycleSplits (nextGap 0))
  by_cases either : ValidRows q (displayedCycleSplits (cycleCenter n false))
  · refine ⟨true,single_risk est true ht htu ?_⟩
    intro h
    exact shifted hn ((same_fingerprint (cycle_proper _) either).symm.trans
      (same_fingerprint (cycle_proper _) h))
  exact ⟨false,single_risk est false ht htu either⟩

end

end QuartetBlobProof
