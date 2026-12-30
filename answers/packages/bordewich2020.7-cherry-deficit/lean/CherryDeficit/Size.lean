module
public import CherryDeficit.Stage
@[expose] public noncomputable section
namespace CherryDeficit
open CherryDeficit.Tree

variable {ι : Type} [Fintype ι]

theorem output_bounds (E : ι → ι → Prop) :
    (taxa ι).card ≤ 2 + 2*Fintype.card ι ∧
    (tests E).card ≤ 1 + Fintype.card ι * (2 + Fintype.card ι) := by
  classical
  constructor
  · unfold taxa
    apply (Finset.card_insert_le ..).trans
    apply le_trans (Nat.add_le_add_right (Finset.card_insert_le ..) _)
    have b := Finset.card_union_le (Finset.univ.image (left (ι:=ι))) (Finset.univ.image (right (ι:=ι)))
    have a := Finset.card_image_le (s:=Finset.univ) (f:=left (ι:=ι))
    have c := Finset.card_image_le (s:=Finset.univ) (f:=right (ι:=ι))
    rw [Finset.card_univ] at a c
    omega
  let U (i : ι) :=
    let t := (indices ι).erase i
    insert (fork (joined i) (pendants t))
      (insert (fork (apart i) (pendants t))
        ((Finset.univ.filter (E i)).image fun j => fork (arrow i j) (pendants (t.erase j))))
  have local_bound (i) (_ : i ∈ Finset.univ) : (U i).card ≤ 2 + Fintype.card ι := by
    have img := Finset.card_image_le (s:=Finset.univ.filter (E i))
      (f:=fun j => fork (arrow i j) (pendants (((indices ι).erase i).erase j)))
    have f := Finset.card_le_univ (Finset.univ.filter (E i))
    unfold U
    dsimp only
    apply (Finset.card_insert_le ..).trans
    apply le_trans (Nat.add_le_add_right (Finset.card_insert_le ..) _)
    omega
  have h := Finset.card_biUnion_le (s:=Finset.univ) (t:=U)
  have b := h.trans (Finset.sum_le_sum local_bound)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at b
  unfold tests
  exact (Finset.card_insert_le ..).trans (by rw [add_comm 1];exact Nat.add_le_add_right b _)

end CherryDeficit
