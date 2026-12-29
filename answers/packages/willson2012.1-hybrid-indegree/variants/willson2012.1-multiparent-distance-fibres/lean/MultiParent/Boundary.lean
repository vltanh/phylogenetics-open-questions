module

public import MultiParent.BoundaryDefs
public import MultiParent.Sampling
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

omit [DecidableEq I] in
theorem boundary_mass_bound (P : Parameters I C) (hP : NonnegativeStar P) (i : I) :
    mass P i ≤ P.prob i * total P i := by
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hP.anchor i)) (hP.pos i).le

omit [DecidableEq I] in
theorem boundary_of_summary (P Q : Parameters I C) (hQ : NonnegativeStar Q)
    (h : summary P = summary Q) : BoundaryFiber P Q.prob := by
  have hm : mass P = mass Q := congrArg Summary.mass h
  have hu : total P = total Q := congrArg Summary.total h
  refine ⟨hQ.pos, hQ.sum, ?_, ?_⟩
  · intro i hi
    have hc : i ∈ C := Classical.byContradiction fun hn => hi (Or.inl hn)
    have ha : P.arm i ≠ 0 := fun hz => hi (Or.inr hz)
    have heq : P.arm i = Q.arm i := congrFun (congrArg Summary.markedArm h) ⟨i,hc⟩
    have hmi := congrFun hm i
    dsimp [mass] at hmi
    rw [← heq] at hmi
    exact (mul_right_cancel₀ ha hmi).symm
  · intro i
    rw [hm, hu]
    exact boundary_mass_bound Q hQ i

theorem boundary_realization (P : Parameters I C) (hP : NonnegativeStar P)
    (q : I → ℝ) (hq : BoundaryFiber P q) :
    NonnegativeStar (reparameterize P q) ∧ SameDistances P (reparameterize P q) := by
  constructor
  · refine ⟨hP.trunk, hP.child, ?_, ?_, hP.witness, hq.pos, hq.sum⟩
    · intro i
      exact div_nonneg (mul_nonneg (hP.pos i).le (hP.arm i)) (hq.pos i).le
    · intro i
      refine sub_nonneg.mpr ((div_le_iff₀ (hq.pos i)).mpr ?_)
      simpa only [mul_comm] using hq.bound i
  · apply sameDistances_of_summary_eq P _ hP.sum hq.sum
    symm
    apply summary_reassemble P q hq.pos
    intro i hi
    by_cases ha : P.arm i = 0
    · simp [mass, ha]
    · have hf : ¬ Free P i := fun h => h.elim (fun hn => hn hi) ha
      rw [hq.fixed i hf, mass, mul_comm]

/-- All fibres at zero or positive normal lengths, including vanishing arms. -/
theorem boundary_fiber [Nontrivial I] (P : Parameters I C) (hP : NonnegativeStar P)
    (Q : Parameters I C) :
    (NonnegativeStar Q ∧ SameDistances P Q) ↔
      (BoundaryFiber P Q.prob ∧ Q = reparameterize P Q.prob) := by
  constructor
  · rintro ⟨hQ, hD⟩
    have h := summary_eq_of_sameDistances P Q hP.sum hQ.sum hD
    exact ⟨boundary_of_summary P Q hQ h, quotient_of_summary_eq P Q hQ.pos h⟩
  · rintro ⟨hq, heq⟩
    simpa only [← heq] using boundary_realization P hP Q.prob hq

omit [DecidableEq I] in
theorem slack_gap (P : Parameters I C) (hP : NonnegativeStar P) (j : I) :
    Slack P j ↔ mass P j / total P j < P.prob j := by
  by_cases ha : P.arm j = 0
  · simp [Slack, mass, ha, hP.pos j]
  · have hp : 0 < P.arm j := lt_of_le_of_ne (hP.arm j) (Ne.symm ha)
    have hu : 0 < total P j := add_pos_of_pos_of_nonneg hp (hP.anchor j)
    simp only [Slack, ha, false_or, div_lt_iff₀ hu]
    unfold mass total
    rw [mul_lt_mul_iff_right₀ (hP.pos j), lt_add_iff_pos_right]

omit [DecidableEq I] in
theorem weak_lower_bound (P : Parameters I C) (hP : NonnegativeStar P)
    (q : I → ℝ) (hq : BoundaryFiber P q) (i : I) :
    mass P i / total P i ≤ q i := by
  rcases (add_nonneg (hP.arm i) (hP.anchor i)).eq_or_lt with h|h
  · have hu : total P i = 0 := h.symm
    simp [hu, (hq.pos i).le]
  · exact (div_le_iff₀ h).mpr (hq.bound i)

omit [DecidableEq I] in
theorem increase_exists (p q : I → ℝ) (hs : (∑ i, p i) = ∑ i, q i)
    (hne : p ≠ q) : ∃ i, p i < q i := by
  by_contra hn
  have hle : ∀ i ∈ Finset.univ, q i ≤ p i :=
    fun i _ => le_of_not_gt fun h => hn ⟨i, h⟩
  exact hne (funext fun i =>
    ((Finset.sum_eq_sum_iff_of_le hle).mp hs.symm i (Finset.mem_univ i)).symm)

omit [DecidableEq I] in
theorem rigid_probabilities (P : Parameters I C) (hP : NonnegativeStar P)
    (hr : Rigid P) (q : I → ℝ) (hq : BoundaryFiber P q) : q = P.prob := by
  by_contra hn
  have hs := hq.sum.trans hP.sum.symm
  obtain ⟨i, hi⟩ := increase_exists P.prob q hs.symm (Ne.symm hn)
  obtain ⟨j, hj⟩ := increase_exists q P.prob hs hn
  have fi : Free P i := Classical.byContradiction fun h => hi.ne (hq.fixed i h).symm
  have fj : Free P j := Classical.byContradiction fun h => hj.ne (hq.fixed j h)
  have sj := (slack_gap P hP j).mpr ((weak_lower_bound P hP q hq j).trans_lt hj)
  exact hi.not_ge ((hr i j fi fj sj).symm ▸ hj.le)

theorem boundary_transfer (P : Parameters I C) (hP : NonnegativeStar P)
    (i j : I) (hij : i ≠ j) (hi : Free P i) (hj : Free P j)
    (δ : ℝ) (hδ : 0 < δ) (hd : δ < P.prob j - mass P j / total P j) :
    BoundaryFiber P (shift P.prob i j δ) := by
  have hu (k : I) : 0 ≤ total P k := add_nonneg (hP.arm k) (hP.anchor k)
  have hm : 0 ≤ mass P j / total P j :=
    div_nonneg (mul_nonneg (hP.pos j).le (hP.arm j)) (hu j)
  have hjp : 0 < P.prob j - δ := by linarith
  have hjb : mass P j ≤ (P.prob j - δ) * total P j := by
    rcases (hu j).eq_or_lt with h|h
    · have h0 := boundary_mass_bound P hP j
      rw [← h] at h0 ⊢
      simpa using h0
    · exact (div_lt_iff₀ h).mp (by linarith) |>.le
  refine ⟨?_, (sum_shift P.prob i j δ).trans hP.sum, ?_, ?_⟩
  · intro k
    by_cases hki : k = i
    · subst k
      simpa [shift, hij] using add_pos (hP.pos i) hδ
    · by_cases hkj : k = j
      · subst k
        simpa [shift, Ne.symm hij] using hjp
      · simpa [shift, hki, hkj] using hP.pos k
  · intro k hk
    have hki : k ≠ i := fun h => hk (h.symm ▸ hi)
    have hkj : k ≠ j := fun h => hk (h.symm ▸ hj)
    simp [shift, hki, hkj]
  · intro k
    by_cases hki : k = i
    · subst k
      have h := (boundary_mass_bound P hP i).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) (hu i))
      simpa [shift, hij] using h
    · by_cases hkj : k = j
      · subst k
        simpa [shift, Ne.symm hij] using hjb
      · simpa [shift, hki, hkj] using boundary_mass_bound P hP k

/-- Exact sampling criterion when zero normal lengths are allowed. -/
theorem boundary_sampling [Nontrivial I] (P : Parameters I C) (hP : NonnegativeStar P) :
    BoundaryIdentifiable P ↔ Rigid P := by
  constructor
  · intro hu i j hi hj hs
    by_contra hij
    let δ := (P.prob j - mass P j / total P j) / 2
    have hg := (slack_gap P hP j).mp hs
    have hd : 0 < δ := by dsimp [δ]; linarith
    have hq := boundary_transfer P hP i j hij hi hj δ hd (by dsimp [δ]; linarith)
    obtain ⟨hv,he⟩ := boundary_realization P hP _ hq
    have heq := congrFun (congrArg Parameters.prob (hu _ hv he)) i
    simp [reparameterize, shift, hij] at heq
    linarith
  · intro hr Q hQ hD
    obtain ⟨hf,heq⟩ := (boundary_fiber P hP Q).mp ⟨hQ,hD⟩
    rw [rigid_probabilities P hP hr Q.prob hf] at heq
    exact (quotient_of_summary_eq P P hP.pos rfl).trans heq.symm

end

end MultiParent
