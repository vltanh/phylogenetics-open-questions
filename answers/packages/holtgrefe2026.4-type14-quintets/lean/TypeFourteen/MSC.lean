module

public import TypeFourteen.MSCDefs
public import TypeFourteen.Main

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen


/-- Lemma 6. A top triple locates the middle leaf by its unique least probable pairing. -/
theorem triple_contrasts (P : Spine) (i : Fin 3) :
    (probe P).L i = P.z i*(1-P.x) ∧ (probe P).R i = (1-P.z i)*(1-P.y) := by
  simp [probe, tripleCF, cf]
  constructor <;> ring

theorem middle_minimum (P : Spine) (hp : physical P) (i : Fin 3) :
    0 < (probe P).L i ∧ 0 < (probe P).R i := by
  rw [(triple_contrasts P i).1, (triple_contrasts P i).2]
  exact ⟨mul_pos (hp.1 i).1 (sub_pos.mpr hp.2.2.1.2),
    mul_pos (sub_pos.mpr (hp.1 i).2) (sub_pos.mpr hp.2.2.2.1.2)⟩

/-- Lemma 6. Differencing two top-pair contrasts cancels the far end. -/
theorem pair_contrast (P : Spine) (i j : Fin 3) (h : i ≠ j) :
    (probe P).J i j =
      -(probe P).L i * (P.z j*P.X*sideFactor P.near P.k i j + (1-P.z j)*P.y) := by
  rw [(triple_contrasts P i).1]
  simp [probe, h, pairCF, cf]
  ring

/-- Theorem 7. The orientation contrast vanishes exactly when the center-indexed
bottom taxon is the one with an unshared parent on this side. -/
theorem direction_identity (P : Spine) :
    direction (probe P) = (probe P).L 0 * (probe P).L 2 * P.z 1 * P.X *
      (sideFactor P.near P.k 2 1 - sideFactor P.near P.k 0 1) := by
  unfold direction
  rw [pair_contrast P 0 1 (by decide), pair_contrast P 2 1 (by decide)]
  ring

theorem direction_recovery (P : Spine) (hp : physical P) :
    TypeFourteen.singleton (probe P) = P.near := by
  have hc : 0 < (probe P).L 0 * (probe P).L 2 * P.z 1 * P.X :=
    mul_pos (mul_pos (mul_pos (middle_minimum P hp 0).1 (middle_minimum P hp 2).1)
      (hp.1 1).1) hp.2.1.1
  have hk := hp.2.2.2.2.2.1.2
  have h := direction_identity P
  unfold TypeFourteen.singleton
  generalize he : P.near = e at *
  fin_cases e
  · simp [sideFactor] at h
    rw [ite_eq_left (show direction (probe P) < 0 by
      rw [h]
      exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hk))]
    rfl
  · simp [sideFactor] at h
    simp [h]
  · simp [sideFactor] at h
    have hd : 0 < direction (probe P) := by
      rw [h]
      exact mul_pos hc (sub_pos.mpr hk)
    rw [ite_eq_right hd.not_gt, ite_eq_left hd]
    rfl

lemma reverse_physical (P : Spine) (hp : physical P) : physical (reverseSpine P) := by
  rcases hp with ⟨hz,hX,hx,hy,hY,hk,hh,hn⟩
  exact ⟨positive_complement _ hz,hY,hy,hx,hX,hh,hk,Ne.symm hn⟩

theorem both_ends (P : Spine) (hp : physical P) :
    TypeFourteen.singleton (probe P) = P.near ∧
    TypeFourteen.singleton (probe (reverseSpine P)) = P.far := by
  exact ⟨direction_recovery P hp, direction_recovery _ (reverse_physical P hp)⟩

theorem orientation_determined (P Q : Spine) (hp : physical P) (hq : physical Q)
    (he : probe P = probe Q) : P.near = Q.near := by
  rw [← direction_recovery P hp, he, direction_recovery Q hq]

end TypeFourteenProof
