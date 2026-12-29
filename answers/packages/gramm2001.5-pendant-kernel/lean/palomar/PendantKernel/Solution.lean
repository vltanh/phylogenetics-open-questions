module
public import PendantKernel.Results
public section

namespace PendantKernelChallenge
open PendantKernel

theorem kernel_correct (h : Nat) (oracle : Instance → Bool) (Y N I : Instance)
    (yl : yes Y) (nl : ¬yes N) (ys : Y.taxa.card≤5) (ns : N.taxa.card≤5)
    (correct : (I.budget+h-1)/h<I.taxa.card → (oracle I=true ↔ yes I)) :
    (yes (kernel h oracle Y N I) ↔ yes I) ∧
      (kernel h oracle Y N I).taxa.card ≤ max 5 ((I.budget+h-1)/h) := by
  exact PendantKernel.kernel_correct h oracle Y N I yl nl ys ns correct

theorem recognition (V M : Finset Nat) (Q : Table) (R : PendantKernel.Tree) (wf : wellFormed V Q)
    (good : Certified V M Q R) :
    ∃ o∈V\M, ∃ a∈M, ∃ b∈M, a≠b ∧ candidate V Q o a b=M := by
  exact PendantKernel.recognition V M Q R wf good

theorem graft_score (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (roots : Nat → PendantKernel.Tree) (U : PendantKernel.Tree) (wf : wellFormed V Q) (good : partition V Q groups)
    (inputTree : valid (groups.image rep) U)
    (inner : ∀ g∈groups,valid g (roots (rep g)) ∧
      (g.card=1 ∨ Certified V g Q (roots (rep g)))) :
    valid V (graft roots U) ∧ score V Q (graft roots U)=score (groups.image rep) Q U (mass groups) := by
  exact PendantKernel.graft_score V Q groups roots U wf good inputTree inner

theorem quotient_value (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (nonempty : V.Nonempty) (wf : wellFormed V Q) (good : partition V Q groups) :
    optimum V Q=optimum (groups.image rep) Q (mass groups) := by
  exact PendantKernel.quotient_value V Q groups nonempty wf good

theorem min_mul_cap (K a b : Nat) :
    min K (min K a*min K b)=min K (a*b) := by
  exact PendantKernel.min_mul_cap K a b

theorem cap_product (K : Nat) (s : List Nat) :
    min K ((s.map (min K)).prod)=min K s.prod := by
  exact PendantKernel.cap_product K s

theorem cap_sum (K : Nat) (a b : List Nat) (same : a.map (min K)=b.map (min K)) :
    min K a.sum=min K b.sum := by
  exact PendantKernel.cap_sum K a b same

theorem deletion (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (k : Nat) (keep : Finset Nat → Finset Nat) (nonempty : V.Nonempty)
    (wf : wellFormed V Q) (good : partition V Q groups)
    (sizes : ∀ g∈groups,keep g⊆g ∧ (keep g).card=min g.card (k+1)) :
    min (k+1) (optimum V Q)=min (k+1) (optimum (groups.biUnion keep) Q) := by
  exact PendantKernel.deletion V Q groups k keep nonempty wf good sizes

theorem sharp_words : (partnerLists.map (fun rows => (rows.map
    (distance [0,0,2,1])).mergeSort (·≤·))) =
    [[1,3,3,3,4],[2,2,3,3,4],[2,2,2,3,3]] := by
  exact PendantKernel.sharp_words

theorem sharp_threshold (k : Nat) (pos : 0 < k) :
    ∃ (V M : Finset Nat) (Q : Table) (R : PendantKernel.Tree), wellFormed V Q ∧ Certified V M Q R ∧
      M.card=k+1 ∧ optimum V Q=k+1 ∧
      ∀ x∈M,optimum (V.erase x) Q=k := by
  exact PendantKernel.sharp_threshold k pos

end PendantKernelChallenge
