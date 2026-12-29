import NelpPairs.Instances

namespace NelpPairs.Mixed

open scoped Classical

private lemma byRoutes (w : Params) (b : Bool) (h p q : ℝ) :
    PairDisplay (net w b) 0 1 h p q ↔
      ∃ P ∈ routes w b 5, ∃ Q ∈ routes w b 6,
        compatible P Q ∧ h = commonPrefixLength P Q ∧
          p = pathLength P - commonPrefixLength P Q ∧
          q = pathLength Q - commonPrefixLength P Q := by
  constructor
  · rintro ⟨P,Q,a,c,t,rfl,m,n⟩
    exact ⟨P,exhaustive a,Q,exhaustive c,t,rfl,m,n⟩
  rintro ⟨P,a,Q,c,t,rfl,m,n⟩
  exact ⟨P,Q,along a,along c,t,rfl,m,n⟩

set_option maxHeartbeats 1500000 in
lemma leftCodes (w : Params) (h p q : ℝ) :
    PairDisplay (net w false) 0 1 h p q ↔ spectrum w h p q := by
  rw [byRoutes]
  simp [routes, left, or_and_right, and_or_left, exists_or]
  simp only [compatible, List.forall_mem_cons]
  simp [commonPrefixLength, pathLength, spectrum, or_and_right,
    and_or_left]
  ring_nf
  simp only [or_assoc, or_left_comm, or_comm]

set_option maxHeartbeats 1500000 in
lemma rightCodes (w : Params) (h p q : ℝ) :
    PairDisplay (net w true) 0 1 h p q ↔ spectrum w h p q := by
  rw [byRoutes]
  simp [routes, right, or_and_right, and_or_left, exists_or]
  simp only [compatible, List.forall_mem_cons]
  have hd : w.c ≠ w.c + w.d := by linarith only [w.hd]
  simp [hd, hd.symm, w.hd.ne', commonPrefixLength, pathLength, spectrum, or_and_right,
    and_or_left]
  ring_nf
  simp only [or_assoc, or_left_comm, or_comm]
  have duplicate (a b : Prop) : (a ∨ a ∨ b) ↔ (a ∨ b) := by tauto
  simp only [duplicate]

end NelpPairs.Mixed
