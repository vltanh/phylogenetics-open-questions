module

public import PendantClustering.Packing
public import PendantClustering.Graft

@[expose] public section
namespace PendantClustering

private instance (X : Taxa) (H J : Hierarchy) (Q : Taxa) : Decidable (badTriple X H J Q) := by
  unfold badTriple
  infer_instance

private instance (X : Taxa) (H J P : Hierarchy) : Decidable (packing X H J P) := by
  unfold packing
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem comb_two_packing :
    packing (comb 2).1.labels (comb 2).1.clades (comb 2).2.clades combTwoTriples ∧
    combTwoTriples.card = 3 := by
  decide +kernel

private theorem combTwo_models :
    Models (comb 2).1.labels (comb 2).1.clades ∧ Models (comb 2).1.labels (comb 2).2.clades := by
  constructor
  · exact ⟨(comb 2).1, by simp only [comb, combPair, W, Tree.valid, Tree.labels]; decide +kernel, rfl, rfl⟩
  · exact ⟨(comb 2).2, by simp only [comb, combPair, W, Tree.valid, Tree.labels]; decide +kernel,
      by decide +kernel, rfl⟩

theorem comb_two_lower (E F : Hierarchy)
    (af : agreement (comb 2).1.labels (comb 2).1.clades (comb 2).2.clades E F) :
    3 ≤ E.card := by
  rw [← comb_two_packing.2]
  exact packing_bound _ _ _ _ _ _ combTwo_models.1 combTwo_models.2 comb_two_packing.1 af

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem comb_two_optimum :
    let X := (comb 2).1.labels
    let H := (comb 2).1.clades
    let J := (comb 2).2.clades
    (groups H J = {X}) ∧ combTwoCuts.card = 3 ∧
    agreement X H J combTwoCuts combTwoCuts ∧ acyclic H J (forest X combTwoCuts) ∧
    ∀ E F, agreement X H J E F → 3 ≤ E.card := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have h := matched_graft_of_backbones (comb 2).1.labels {1} {3,6} (comb 2).1.clades (comb 2).2.clades
    combTwo_models.1 combTwo_models.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨h.1,h.2,comb_two_lower⟩

end PendantClustering
