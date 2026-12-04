module

public import MomentSweep.Labelling
public import MomentSweep.Orient
import all MomentSweep.Defs

public section
namespace MomentSweep

private abbrev ExpandedScore (N s : ℕ) := {t : Tree // ExpandedAt N t ∧ t.score = s}
private abbrev LabelledScore (N s : ℕ) := {t : Tree // LabelledAt N t ∧ t.score = s}

private def orientScore {N s : ℕ} (t : ExpandedScore N s) : LabelledScore N s :=
  ⟨orderedTree t.val,
    ⟨orderedTree_valid t.val (t.property.1.nodup_iff.mpr List.nodup_range),
      (orderedTree_labels t.val).trans t.property.1⟩,
    (orderedTree_score t.val).trans t.property.2⟩

private def fiberEquiv {N s : ℕ} (t : LabelledScore N s) :
    {w : ExpandedScore N s // orientScore w = t} ≃ {w : Tree // orderedTree w = t.val} where
  toFun w := ⟨w.val.val, congrArg Subtype.val w.property⟩
  invFun w :=
    have hperm : (orderedTree w.val).labels.Perm (List.range (N+1)) := by
      rw [w.property]
      exact t.property.1.2
    have hscore : (orderedTree w.val).score = s := by
      rw [w.property]
      exact t.property.2
    ⟨⟨w.val,(orderedTree_labels w.val).symm.trans hperm,
      (orderedTree_score w.val).symm.trans hscore⟩,Subtype.ext w.property⟩
  left_inv w := rfl
  right_inv w := rfl

set_option maxHeartbeats 2200000 in
private theorem expanded_labelled_frequency (N s : ℕ) :
    frequency ExpandedAt N s = 2^N * frequency LabelledAt N s := by
  classical
  letI : Finite {t : Tree // ExpandedAt N t} := expanded_finite N
  letI : Finite (ExpandedScore N s) :=
    Finite.of_injective (fun t : ExpandedScore N s => (⟨t.val,t.property.1⟩ : {t : Tree // ExpandedAt N t}))
      (fun _ _ h => Subtype.ext (congrArg (fun t : {t : Tree // ExpandedAt N t} => t.val) h))
  letI : Finite (LabelledScore N s) :=
    Finite.of_injective (fun t : LabelledScore N s => (⟨t.val,t.property.1.2⟩ : {t : Tree // ExpandedAt N t}))
      (fun _ _ h => Subtype.ext (congrArg (fun t : {t : Tree // ExpandedAt N t} => t.val) h))
  letI : Fintype (ExpandedScore N s) := Fintype.ofFinite _
  letI : Fintype (LabelledScore N s) := Fintype.ofFinite _
  have hcard (t : LabelledScore N s) : Nat.card {w : ExpandedScore N s // orientScore w = t} = 2^N := by
    have hlen : t.val.labels.length = N+1 := t.property.1.2.length_eq.trans List.length_range
    rw [Nat.card_congr (fiberEquiv t), order_fiber_card t.val t.property.1.1, hlen, Nat.add_sub_cancel]
  unfold frequency
  change Nat.card (ExpandedScore N s) = 2^N * Nat.card (LabelledScore N s)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (orientScore (N:=N) (s:=s))),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Nat.cast_id, Nat.mul_comm]

private theorem totals_ratio (r N : ℕ) :
    2^N * total LabelledAt r N = (N+1).factorial * total PlaneAt r N := by
  unfold total
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← expanded_labelled_frequency, ← expanded_plane_frequency]

theorem pda_transfer (r N : ℕ) : raw r N = (total PlaneAt r N : ℚ) / cat N := by
  have ratio (j : ℕ) :
      (2 : ℚ)^N * (total LabelledAt j N : ℚ) = ((N+1).factorial : ℚ) * (total PlaneAt j N : ℚ) := by
    exact_mod_cast totals_ratio j N
  have two : (2 : ℚ)^N ≠ 0 := by positivity
  have fac : ((N+1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (N+1)).ne.symm
  unfold raw
  rw [← mul_div_mul_left _ _ two, ratio r, ratio 0, mul_div_mul_left _ _ fac, planeTotal_zero]

end MomentSweep
