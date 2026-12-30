module
public import ParsimonyTies.Directions
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

theorem transfer_risk (A B : Graph n) (Y : DataSet n r k → ℝ) (T : Graph n)
    (p : Parameters n) :
    correct (transfer A B Y) T p =
      (if A = T then expectation Y T p else 0) - (if B = T then expectation Y T p else 0) := by
  by_cases u : A = T <;> by_cases v : B = T <;>
    simp [correct,transfer,u,v,expectation,likelihood]

theorem one_transfer (C : Finset (Graph n)) (tests : signedTests C r k)
    (A : Graph n) (ha : A ∈ C) :
    ∃ Z : Rule n r k, balanceOn C Z ∧
      (∀ T ∈ C, ∀ p, legal r T p → 0 ≤ correct Z T p) ∧ positiveOften A Z := by
  obtain ⟨B,hb,ne,Y,tied,plus,minus,rich⟩ := tests A ha
  refine ⟨transfer A B Y,⟨?_,?_⟩,?_,?_⟩
  · intro x T bad
    by_cases h : Y x = 0
    · simp [transfer,h]
    have u : A ≠ T := fun eq => bad (eq ▸ (tied x h).1)
    have v : B ≠ T := fun eq => bad (eq ▸ (tied x h).2)
    simp [transfer,u,v]
  · intro x
    simp [transfer,sum_sub_distrib,ha,hb]
  · intro T _ p hp
    rw [transfer_risk]
    apply sub_nonneg.mpr
    apply le_trans (b := 0)
    · split
      next e => subst T; exact minus p hp
      exact le_rfl
    split
    next e => subst T; exact plus p hp
    exact le_rfl
  intro p hp ε ep
  obtain ⟨q,hq,close,win⟩ := rich p hp ε ep
  refine ⟨q,hq,close,?_⟩
  simpa only [transfer_risk,ite_true,ite_eq_right ne.symm,sub_zero] using win

theorem combine (C : Finset (Graph n)) (tests : signedTests C r k) :
    ∃ Z : Rule n r k, balanceOn C Z ∧
      (∀ T ∈ C, ∀ p, legal r T p → 0 ≤ correct Z T p) ∧
      (∀ T ∈ C, positiveOften T Z) := by
  choose! z good weak rich using one_transfer C tests
  let Z : Rule n r k := fun x T => ∑ A ∈ C, z A x T
  have eq (T) (p) : correct Z T p = ∑ A ∈ C, correct (z A) T p := by
    simp only [correct,Z,mul_sum]
    rw [sum_comm]
  refine ⟨Z,⟨?_,?_⟩,?_,?_⟩
  · intro x T bad
    exact sum_eq_zero fun A h => (good A h).1 x T bad
  · intro x
    unfold Z
    rw [sum_comm]
    exact sum_eq_zero fun A h => (good A h).2 x
  · intro T ht p hp
    rw [eq]
    exact sum_nonneg fun A h => weak A h T ht p hp
  intro T ht p hp ε ep
  obtain ⟨q,hq,close,win⟩ := rich T ht p hp ε ep
  refine ⟨q,hq,close,?_⟩
  rw [eq]
  exact win.trans_le (single_le_sum (f := fun A => correct (z A) T q)
    (fun A h => weak A h T ht q hq) ht)

theorem dominates_of_tests (C : Finset (Graph n)) (D : Rule n r k)
    (hD : stochastic C D) (hSupport : ∀ x T, 0 < D x T ↔ minimumScore C x T)
    (tests : signedTests C r k) :
    ∃ F : Rule n r k, stochastic C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧
      (∀ T ∈ C, denseGain T D F) ∧
      (∀ x T, 0 < F x T ↔ minimumScore C x T) := by
  obtain ⟨Z,ok,weak,win⟩ := combine C tests
  have z : direction C D Z := by
    refine ⟨fun x T bad => ok.1 _ _ (fun h => bad h.1),ok.2,?_⟩
    intro x T zero
    exact (ok.1 x T (fun h => ((hSupport x T).mpr h).ne' zero)).ge
  obtain ⟨α,ha,st,keep⟩ := feasible_direction hD z
  refine ⟨_,st,?_,?_,?_⟩
  · intro T ht p hp
    rw [shift_risk]
    exact le_add_of_nonneg_right (mul_nonneg ha.le (weak T ht p hp))
  · intro T ht p hp ε ep
    obtain ⟨q,hq,close,lt⟩ := win T ht p hp ε ep
    refine ⟨q,hq,close,?_⟩
    rw [shift_risk]
    exact lt_add_of_pos_right _ (mul_pos ha lt)
  intro x T
  refine ⟨fun h => ?_,fun a => keep x T ((hSupport x T).mpr a)⟩
  by_contra bad
  rw [shifted,ok.1 x T bad,mul_zero,add_zero] at h
  exact bad ((hSupport x T).mp h)

end ParsimonyTies
