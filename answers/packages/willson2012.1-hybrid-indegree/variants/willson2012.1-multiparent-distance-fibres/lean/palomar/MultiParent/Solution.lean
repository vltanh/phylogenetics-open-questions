import MultiParent.Main

namespace MultiParentChallenge
open MultiParent
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

theorem scaffold_pendant_inverse (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) (i : I) :
    recoverPendant p (attachmentData p M) i = M.pendant i := by
  exact MultiParent.scaffold_pendant_inverse p hp hn M hd i

theorem scaffold_child_inverse (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) :
    recoverAttachmentChild p (attachmentData p M) = M.child := by
  exact MultiParent.scaffold_child_inverse p hp hn M hd

theorem scaffold_identifiable (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M N : AttachmentParameters I)
    (hM : ∀ i, M.cross i i = 0) (hN : ∀ i, N.cross i i = 0)
    (hD : attachmentData p M = attachmentData p N) : M = N := by
  exact MultiParent.scaffold_identifiable p hp hn M N hM hN hD

theorem sameDistances_iff_summary_eq [Nontrivial I] (P Q : Parameters I C)
    (hp : ∑ i, P.prob i = 1) (hq : ∑ i, Q.prob i = 1) :
    SameDistances P Q ↔ summary P = summary Q := by
  exact MultiParent.sameDistances_iff_summary_eq P Q hp hq

theorem complete_fiber [Nontrivial I] (P : Parameters I C) (hP : Valid P)
    (Q : Parameters I C) :
    (Valid Q ∧ SameDistances P Q) ↔
      (ProbabilityFiber P Q.prob ∧ Q = reparameterize P Q.prob) := by
  exact MultiParent.complete_fiber P hP Q

theorem identifiable_iff_sampling [Nontrivial I] (P : Parameters I C) (hP : Valid P) :
    Identifiable P ↔ (Finset.univ \ C).card ≤ 1 := by
  exact MultiParent.identifiable_iff_sampling P hP

end MultiParentChallenge
