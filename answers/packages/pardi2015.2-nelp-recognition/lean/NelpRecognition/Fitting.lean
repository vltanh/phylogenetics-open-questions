module

public import NelpRecognition.Cover
public import NelpRecognition.Score
public import NelpRecognition.Bounds

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open NelpRecognition.Metric NelpRecognition.Metric.Trace Finset
open scoped Classical

variable {n m : ℕ}
variable {N : Network n m} {S : Finset (FullTreeCode m)} {x : Fin m}
variable {u v : Vert n} {p q : Metric.WeightedPath n}

theorem fitting_budget (hf : FunnelFree N) (hs : isSignature N S)
    (Y : Finset (FullTreeCode m)) (better : loss Y S < Y.card) :
    ∃ E : Finset (Step n),
      E.card ≤ Y.card * (m * ((2 * Y.card - 1) * (m - 1) + 1)) ∧
      ∃ F : Finset (FullTreeCode m), F.Nonempty ∧ F ⊆ S ∧ loss Y F ≤ loss Y S ∧
        ∀ D, restrictedImage N (fun e => decide (e ∈ E)) D ↔ D ∈ F := by
  let _ : DecidableEq (FullTreeCode m) := fun _ _ => Classical.propDecidable _
  obtain ⟨hit,budget⟩ := score_budget Y S better
  obtain ⟨E,small,_,F,keep,sub,ok⟩ := bounded_witness hf hs (Y ∩ S) inter_subset_right
  refine ⟨E,small.trans ?_,F,hit.mono keep,sub,trimming Y S F keep sub,ok⟩
  exact Nat.mul_le_mul (card_le_card inter_subset_left) (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _))

theorem finite_optimum {T : Type} (Y : Finset T) (ok : Finset T → Prop)
    (pool : Finset (Finset T)) (valid : ∀ s ∈ pool, ok s)
    (initial : ∃ s, ok s ∧ loss Y s < Y.card)
    (cover : ∀ s, ok s → loss Y s < Y.card → ∃ t ∈ pool, loss Y t ≤ loss Y s) :
    ∃ t ∈ pool, ok t ∧ ∀ s, ok s → loss Y t ≤ loss Y s := by
  obtain ⟨s,hs,cheap⟩ := initial
  obtain ⟨u,hu,le⟩ := cover s hs cheap
  obtain ⟨t,ht,best⟩ := exists_min_image pool (loss Y) ⟨u,hu⟩
  refine ⟨t,ht,valid t ht,?_⟩
  intro v hv
  by_cases cut : loss Y v < Y.card
  · obtain ⟨w,hw,hwv⟩ := cover v hv cut
    exact (best w hw).trans hwv
  exact (best u hu).trans (le.trans (cheap.le.trans (le_of_not_gt cut)))

end NelpRecognition
