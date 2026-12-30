module

public import MultiParent.Distances

@[expose] public section
namespace MultiParent

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

omit [DecidableEq I] in
theorem mass_pos (P : Parameters I C) (hP : Valid P) (i : I) : 0 < mass P i :=
  mul_pos (hP.2.2.2.2.2.1 i) (hP.2.2.1 i)

omit [DecidableEq I] in
theorem total_pos (P : Parameters I C) (hP : Valid P) (i : I) : 0 < total P i :=
  add_pos (hP.2.2.1 i) (hP.2.2.2.1 i)

omit [DecidableEq I] in
theorem self_in_fiber (P : Parameters I C) (hP : Valid P) :
    ProbabilityFiber P P.prob := by
  refine ⟨hP.2.2.2.2.2.1, hP.2.2.2.2.2.2, ?_, ?_⟩
  · intro i hi; rfl
  · intro i
    dsimp [mass, total]
    nlinarith [hP.2.2.2.2.2.1 i, hP.2.2.2.1 i]

omit [DecidableEq I] in
theorem probabilityFiber_iff (P : Parameters I C) (hP : Valid P) (q : I → ℝ) :
    ProbabilityFiber P q ↔
      (∑ i, q i = 1) ∧ (∀ i ∈ C, q i = P.prob i) ∧
        (∀ i, mass P i / total P i < q i) := by
  constructor
  · intro hq
    refine ⟨hq.2.1, hq.2.2.1, ?_⟩
    intro i
    exact (div_lt_iff₀ (total_pos P hP i)).mpr (hq.2.2.2 i)
  · rintro ⟨hsum, hmarked, hlower⟩
    refine ⟨?_, hsum, hmarked, ?_⟩
    · intro i
      exact lt_trans (div_pos (mass_pos P hP i) (total_pos P hP i)) (hlower i)
    · intro i
      exact (div_lt_iff₀ (total_pos P hP i)).mp (hlower i)

omit [DecidableEq I] in
theorem reparameterize_valid (P : Parameters I C) (hP : Valid P)
    (q : I → ℝ) (hq : ProbabilityFiber P q) : Valid (reparameterize P q) := by
  refine ⟨hP.1, hP.2.1, ?_, ?_, hP.2.2.2.2.1, hq.1, hq.2.1⟩
  · intro i
    exact div_pos (mass_pos P hP i) (hq.1 i)
  · intro i
    change 0 < total P i - mass P i / q i
    apply sub_pos.mpr
    apply (div_lt_iff₀ (hq.1 i)).mpr
    simpa only [mul_comm] using hq.2.2.2 i

omit [Fintype I] [DecidableEq I] in
theorem summary_reassemble (P : Parameters I C)
    (q : I → ℝ) (hq : ∀ i, 0 < q i)
    (hm : ∀ i ∈ C, P.arm i * q i = mass P i) :
    summary (reparameterize P q) = summary P := by
  apply Summary.ext
  · rfl
  · rfl
  · funext i
    change mass P i / q i + (total P i - mass P i / q i) = total P i
    ring
  · funext i
    change q i * (mass P i / q i) = mass P i
    have hn : q i ≠ 0 := ne_of_gt (hq i)
    field_simp
  · funext i
    change mass P i / q i = P.arm i
    exact (div_eq_iff (hq i).ne').mpr (hm i i.property).symm
  · rfl

omit [DecidableEq I] in
theorem reparameterize_summary (P : Parameters I C) (hP : Valid P)
    (q : I → ℝ) (hq : ProbabilityFiber P q) :
    summary (reparameterize P q) = summary P := by
  apply summary_reassemble P q hq.1
  intro i hi
  have heq : q i = P.prob i := hq.2.2.1 i hi
  have heq : q i * P.arm i = P.prob i * P.arm i :=
    (mul_left_inj' (hP.2.2.1 i).ne').mpr heq
  simpa only [mass, mul_comm] using heq

omit [DecidableEq I] in
theorem reparameterize_self (P : Parameters I C) (hP : Valid P) :
    reparameterize P P.prob = P := by
  apply Parameters.ext
  · rfl
  · rfl
  · funext i
    change P.prob i * P.arm i / P.prob i = P.arm i
    have hn : P.prob i ≠ 0 := ne_of_gt (hP.2.2.2.2.2.1 i)
    field_simp
  · funext i
    change P.arm i + P.anchor i - P.prob i * P.arm i / P.prob i = P.anchor i
    have hn : P.prob i ≠ 0 := ne_of_gt (hP.2.2.2.2.2.1 i)
    field_simp; ring
  · rfl
  · rfl

omit [DecidableEq I] in
theorem fiber_of_summary_eq (P Q : Parameters I C) (hP : Valid P) (hQ : Valid Q)
    (h : summary P = summary Q) : ProbabilityFiber P Q.prob := by
  have hm : mass P = mass Q := congrArg Summary.mass h
  have hu : total P = total Q := congrArg Summary.total h
  have ha : (fun i : {i // i ∈ C} => P.arm i) =
      (fun i : {i // i ∈ C} => Q.arm i) := congrArg Summary.markedArm h
  refine ⟨hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2, ?_, ?_⟩
  · intro i hi
    have hai : P.arm i = Q.arm i := congrFun ha ⟨i, hi⟩
    have hmi := congrFun hm i
    dsimp [mass] at hmi
    rw [← hai] at hmi
    exact (mul_right_cancel₀ (ne_of_gt (hP.2.2.1 i)) hmi).symm
  · intro i
    rw [hm, hu]
    exact (self_in_fiber Q hQ).2.2.2 i

omit [Fintype I] [DecidableEq I] in
theorem quotient_of_summary_eq (P Q : Parameters I C)
    (hQ : ∀ i, 0 < Q.prob i) (h : summary P = summary Q) : Q = reparameterize P Q.prob := by
  have ht : P.trunk = Q.trunk := congrArg Summary.trunk h
  have hc : P.child = Q.child := congrArg Summary.child h
  have hm : mass P = mass Q := congrArg Summary.mass h
  have hu : total P = total Q := congrArg Summary.total h
  have hw : P.witness = Q.witness := congrArg Summary.witness h
  apply Parameters.ext
  · exact ht.symm
  · exact hc.symm
  · funext i
    change Q.arm i = mass P i / Q.prob i
    rw [hm]
    have hn : Q.prob i ≠ 0 := ne_of_gt (hQ i)
    dsimp [mass]
    field_simp
  · funext i
    change Q.anchor i = total P i - mass P i / Q.prob i
    rw [hm, hu]
    have hn : Q.prob i ≠ 0 := ne_of_gt (hQ i)
    dsimp [mass, total]
    field_simp; ring
  · exact hw.symm
  · rfl

omit [DecidableEq I] in
theorem eq_reparameterize_of_summary_eq (P Q : Parameters I C)
    (hQ : Valid Q) (h : summary P = summary Q) : Q = reparameterize P Q.prob :=
  quotient_of_summary_eq P Q hQ.2.2.2.2.2.1 h

/-- Every admissible probability vector realizes a valid network with the same distances. -/
theorem fiber_realization (P : Parameters I C) (hP : Valid P)
    (q : I → ℝ) (hq : ProbabilityFiber P q) :
    Valid (reparameterize P q) ∧ SameDistances P (reparameterize P q) := by
  refine ⟨reparameterize_valid P hP q hq, ?_⟩
  apply sameDistances_of_summary_eq P (reparameterize P q)
    hP.2.2.2.2.2.2 hq.2.1
  exact (reparameterize_summary P hP q hq).symm

/-- The formulas describe the entire positive parameter fiber of the observed distances. -/
theorem complete_fiber [Nontrivial I] (P : Parameters I C) (hP : Valid P)
    (Q : Parameters I C) :
    (Valid Q ∧ SameDistances P Q) ↔
      (ProbabilityFiber P Q.prob ∧ Q = reparameterize P Q.prob) := by
  constructor
  · rintro ⟨hQ, hD⟩
    have hS := summary_eq_of_sameDistances P Q hP.2.2.2.2.2.2 hQ.2.2.2.2.2.2 hD
    exact ⟨fiber_of_summary_eq P Q hP hQ hS, eq_reparameterize_of_summary_eq P Q hQ hS⟩
  · rintro ⟨hq, hQ⟩
    have hf := fiber_realization P hP Q.prob hq
    simpa only [← hQ] using hf

/-- Known inheritance probabilities determine every length for any number of parents. -/
theorem known_probabilities_identify [Nontrivial I] (P Q : Parameters I C)
    (hP : Valid P) (hQ : Valid Q) (hD : SameDistances P Q) (hp : P.prob = Q.prob) :
    P = Q := by
  have hQform := ((complete_fiber P hP Q).mp ⟨hQ, hD⟩).2
  rw [← hp, reparameterize_self P hP] at hQform
  exact hQform.symm

end MultiParent
