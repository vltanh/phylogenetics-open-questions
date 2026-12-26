import SprtaAugmentation.Main

namespace SprtaAugmentationChallenge

open SprtaAugmentation

theorem interaction_criterion {V : Type*} {E : Type*}
    (base : V → V → Prop) (chosen : E → Prop) (tail head : E → V)
    (hb : Acyclic base) :
    Acyclic (Augmented base chosen tail head) ↔
      Acyclic (Interaction base chosen tail head) := by
  exact SprtaAugmentation.interaction_criterion base chosen tail head hb

theorem port_reduction {I : Type*} {m : ℕ}
    (source target : Fin m → I) (chosen : Fin m → Prop) :
    Acyclic (Augmented (Chain (2 * m)) chosen (portTail source) (portHead target)) ↔
      Acyclic (Proposal chosen source target) := by
  exact SprtaAugmentation.port_reduction source target chosen

theorem weighted_threshold_reduction {I : Type*} {m : ℕ}
    (source target : Fin m → I) (available : Finset (Fin m))
    (w : Fin m → ℚ) (threshold : ℚ) :
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Augmented (Chain (2 * m)) (fun e => e ∈ F)
        (portTail source) (portHead target)) ∧ threshold ≤ retainedWeight w F) ↔
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Proposal (fun e => e ∈ F) source target) ∧
        threshold ≤ retainedWeight w F) := by
  exact SprtaAugmentation.weighted_threshold_reduction source target available w threshold

theorem free_pendant_ports_acyclic {I : Type*} {m : ℕ}
    (source target : Fin m → I) (chosen : Fin m → Prop) :
    Acyclic (Augmented (Chain (2 * m)) chosen (portHead source) (portTail target)) := by
  exact SprtaAugmentation.free_pendant_ports_acyclic source target chosen

end SprtaAugmentationChallenge
