module

public import MultiParent.Defs

@[expose] public section
namespace MultiParent

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

omit [Fintype I] in
theorem sum_times_constant (s : Finset I) (p : I → ℝ) (a : ℝ) :
    (∑ i ∈ s, p i * a) = (∑ i ∈ s, p i) * a := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    ring

@[simp] theorem sum_indicator (i : I) (a : ℝ) :
    (∑ j, if j = i then a else 0) = a := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem weighted_constant (p : I → ℝ) (hp : ∑ i, p i = 1) (a : ℝ) :
    ∑ i, p i * a = a := by
  rw [sum_times_constant, hp, one_mul]

theorem weighted_hybrid (p a : I → ℝ) (hp : ∑ i, p i = 1) (b : ℝ) (i : I) :
    (∑ j, p j * (b + if j = i then 0 else a j + a i)) =
      b + (∑ j, p j * a j) + a i - 2 * (p i * a i) := by
  have hpoint (j : I) : p j * (b + if j = i then 0 else a j + a i) =
      p j * b + p j * a j + p j * a i -
        (if j = i then 2 * (p i * a i) else 0) := by
    by_cases h : j = i
    · subst j; simp; ring
    · simp [h]; ring
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [weighted_constant p hp, weighted_constant p hp]
  simp

theorem distance_eq_summary (P : Parameters I C) (hp : ∑ i, P.prob i = 1)
    (x y : Tip I C) : distance P x y = summaryDistance (summary P) x y := by
  cases x <;> cases y
  all_goals simp only [distance, displayedDistance, summaryDistance, summary, total, mass]
  all_goals first
  | solve | rw [weighted_constant P.prob hp]
  | solve | rw [weighted_constant P.prob hp]; simp only [add_assoc]
  | solve | rw [weighted_constant P.prob hp]; split_ifs <;> simp_all
  | solve | rw [weighted_hybrid P.prob P.arm hp]; ring
  | solve
    | simp_rw [mul_add, Finset.sum_add_distrib, weighted_constant P.prob hp]
      ring

theorem sameDistances_of_summary_eq (P Q : Parameters I C)
    (hp : ∑ i, P.prob i = 1) (hq : ∑ i, Q.prob i = 1)
    (h : summary P = summary Q) : SameDistances P Q := by
  intro x y
  rw [distance_eq_summary P hp, distance_eq_summary Q hq, h]

theorem recover_trunk (P : Parameters I C) (hp : ∑ i, P.prob i = 1)
    (i j : I) (hij : i ≠ j) :
    (distance P .root (.anchor i) + distance P .root (.anchor j) -
      distance P (.anchor i) (.anchor j)) / 2 = P.trunk := by
  simp [distance_eq_summary P hp, summaryDistance, summary, hij]
  ring

theorem recover_total (P : Parameters I C) (hp : ∑ i, P.prob i = 1) (i : I) :
    distance P .root (.anchor i) - P.trunk = total P i := by
  simp [distance_eq_summary P hp, summaryDistance, summary]

theorem recover_mass (P : Parameters I C) (hp : ∑ i, P.prob i = 1) (i : I) :
    (distance P .root .hybrid + distance P .root (.anchor i) -
      distance P .hybrid (.anchor i)) / 2 - P.trunk = mass P i := by
  simp only [distance_eq_summary P hp, summaryDistance, summary]
  ring

theorem recover_child (P : Parameters I C) (hp : ∑ i, P.prob i = 1) :
    distance P .root .hybrid - P.trunk - (∑ i, mass P i) = P.child := by
  simp only [distance_eq_summary P hp, summaryDistance, summary]
  ring

theorem recover_markedArm (P : Parameters I C) (hp : ∑ i, P.prob i = 1)
    (i : {i // i ∈ C}) :
    (distance P .root (.anchor i) + distance P .root (.witness i) -
      distance P (.anchor i) (.witness i)) / 2 - P.trunk = P.arm i := by
  simp [distance_eq_summary P hp, summaryDistance, summary, total]
  ring

theorem recover_witness (P : Parameters I C) (hp : ∑ i, P.prob i = 1)
    (i : {i // i ∈ C}) :
    distance P .root (.witness i) - P.trunk - P.arm i = P.witness i := by
  simp [distance_eq_summary P hp, summaryDistance, summary]
  ring

theorem summary_eq_of_sameDistances [Nontrivial I] (P Q : Parameters I C)
    (hp : ∑ i, P.prob i = 1) (hq : ∑ i, Q.prob i = 1)
    (h : SameDistances P Q) : summary P = summary Q := by
  change ∀ x y, distance P x y = distance Q x y at h
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  have ht : P.trunk = Q.trunk := by
    rw [← recover_trunk P hp i j hij, ← recover_trunk Q hq i j hij]
    simp only [h]
  have hu (i : I) : total P i = total Q i := by
    rw [← recover_total P hp i, ← recover_total Q hq i, h, ht]
  have hm (i : I) : mass P i = mass Q i := by
    rw [← recover_mass P hp i, ← recover_mass Q hq i, h, h, h, ht]
  have hc : P.child = Q.child := by
    rw [← recover_child P hp, ← recover_child Q hq, h, ht]
    simp only [hm]
  have ha (i : {i // i ∈ C}) : P.arm i = Q.arm i := by
    rw [← recover_markedArm P hp i, ← recover_markedArm Q hq i, h, h, h, ht]
  have hw (i : {i // i ∈ C}) : P.witness i = Q.witness i := by
    rw [← recover_witness P hp i, ← recover_witness Q hq i, h, ht, ha]
  exact Summary.ext ht hc (funext hu) (funext hm) (funext ha) (funext hw)

theorem sameDistances_iff_summary_eq [Nontrivial I] (P Q : Parameters I C)
    (hp : ∑ i, P.prob i = 1) (hq : ∑ i, Q.prob i = 1) :
    SameDistances P Q ↔ summary P = summary Q :=
  ⟨summary_eq_of_sameDistances P Q hp hq, sameDistances_of_summary_eq P Q hp hq⟩

end MultiParent
