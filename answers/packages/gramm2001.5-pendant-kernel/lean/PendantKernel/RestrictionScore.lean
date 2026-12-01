module
public import PendantKernel.Quotient
@[expose] public section
namespace PendantKernel

theorem wellFormed_mono (V W : Finset Nat) (Q : Table) (wf : wellFormed V Q)
    (sub : W ⊆ V) : wellFormed W Q := by
  intro q hq
  obtain ⟨qsub,qcard⟩ := Finset.mem_powersetCard.mp hq
  exact wf q (Finset.mem_powersetCard.mpr ⟨qsub.trans sub,qcard⟩)

theorem restriction_score (V W : Finset Nat) (Q : Table) (wf : wellFormed V Q)
    (sub : W ⊆ V) (T R : Tree) (hR : restrict (fun x => decide (x ∈ W)) T = some R) :
    score W Q R ≤ score V Q T := by
  classical
  have same : score W Q R = score W Q T := by
    unfold score
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨qW,qcard⟩ := Finset.mem_powersetCard.mp hq
    have w := wf q (Finset.mem_powersetCard.mpr ⟨qW.trans sub,qcard⟩)
    have hs : (Q q).Nonempty := Finset.card_pos.mp (by rw [w.2]; omega)
    have hc : (q\Q q).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset w.1,qcard,w.2]; omega)
    rw [← apart_restrict q (Q q) hs hc (fun x => decide (x ∈ W))
      (fun x hx => by simpa using qW hx) T R hR]
  rw [same]
  unfold score
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨qW,qcard⟩ := Finset.mem_powersetCard.mp hq
    exact Finset.mem_powersetCard.mpr ⟨qW.trans sub,qcard⟩
  · intros; omega

theorem optimum_restriction_le (V W : Finset Nat) (Q : Table) (wf : wellFormed V Q)
    (sub : W ⊆ V) (nonemptyV : V.Nonempty) (nonemptyW : W.Nonempty) :
    optimum W Q ≤ optimum V Q := by
  obtain ⟨T,validT,costT⟩ := optimum_attained V Q (fun _ => 1) nonemptyV
  obtain ⟨R,hR,validR⟩ := restrict_valid V W T validT sub nonemptyW
  have low := (optimum_le_score W Q (fun _ => 1) R validR).trans
    (restriction_score V W Q wf sub T R hR)
  rwa [costT] at low

end PendantKernel
