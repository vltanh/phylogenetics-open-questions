import NelpPairs.Collision
import NelpPairs.Rigidity
import NelpPairs.Iso
import NelpPairs.IntegerTransport

namespace NelpPairs

open Trace
variable {n m k : ℕ}

theorem reduced_indist {N : Network n m} {M : Network k m} {x y : Fin m}
    {P : Network n 2} {Q : Network k 2} (hObs : Indistinguishable N M)
    (hp : PairReduction N x y P) (hq : PairReduction M x y Q) :
    Indistinguishable P Q := by
  apply (two_indist P Q).mpr
  intro h p q
  rw [(preserves hp).2.2,(preserves hq).2.2,obs,obs]
  exact exists_congr fun D => and_congr (hObs D) Iff.rfl

theorem mixed_reduces_to_two (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M)
    (hMix : ¬ Nelp N ∧ Nelp M) (hObs : Indistinguishable N M) :
    ∃ x y, ∃ (P : Network n 2) (Q : Network k 2),
      PairReduction N x y P ∧ PairReduction M x y Q ∧
      ¬ Nelp P ∧ Nelp Q ∧ Indistinguishable P Q := by
  obtain ⟨x,y,ne,bad⟩ := (nelp_detected_by_pairs N hN).2 hMix.1
  obtain ⟨P,hp⟩ := (restriction_observation N x y ne).1
  obtain ⟨Q,hq⟩ := (restriction_observation M x y ne).1
  exact ⟨x,y,P,Q,hp,hq,bad P hp,(nelp_detected_by_pairs M hM).1.mp hMix.2 x y Q hq,
    reduced_indist hObs hp hq⟩

theorem tree_side_distinguishes (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M) (hObs : Indistinguishable N M)
    (hTree : TreeTopology N ∨ TreeTopology M ∨
      ∀ x y R, PairReduction N x y R → Rectangular R) :
    Nelp N ↔ Nelp M := by
  have same {x y : Fin m} {P : Network n 2} {Q : Network k 2}
      (hp : PairReduction N x y P) (hq : PairReduction M x y Q) : Nelp P ↔ Nelp Q := by
    have fp := hp.2.2.2.1
    have fq := hq.2.2.2.1
    have eq := reduced_indist hObs hp hq
    have left (r : Rectangular P) : Nelp P ↔ Nelp Q :=
      isomorphic_nelp ((rectangular_rigidity P fp r).2 Q fq eq)
    rcases hTree with l|r|t
    · exact left (tree_rectangular P fp ((preserves hp).2.1 l))
    · have rect := tree_rectangular Q fq ((preserves hq).2.1 r)
      exact (isomorphic_nelp ((rectangular_rigidity Q fq rect).2 P fp
        (fun D => (eq D).symm))).symm
    exact left (t x y P hp)
  rw [(nelp_detected_by_pairs N hN).1,(nelp_detected_by_pairs M hM).1]
  constructor
  · intro h x y Q hq
    obtain ⟨P,hp⟩ := (restriction_observation N x y hq.1).1
    exact (same hp hq).mp (h x y P hp)
  intro h x y P hp
  obtain ⟨Q,hq⟩ := (restriction_observation M x y hp.1).1
  exact (same hp hq).mpr (h x y Q hq)

end NelpPairs
