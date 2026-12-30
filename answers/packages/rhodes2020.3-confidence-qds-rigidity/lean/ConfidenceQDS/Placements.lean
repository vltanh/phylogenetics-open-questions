module

public import ConfidenceQDS.Defs

@[expose] public section
namespace ConfidenceQDS

theorem five_leaf_coverage :
    ∀ a b c d : Option (Fin 4), Distinct4 a b c d →
      ∃ (q : Fin 3) (p : Placement), cherryPair q p a b = true ∧ cherryPair q p c d = true := by
  unfold Distinct4
  decide +kernel

theorem five_leaf_realization :
    ∀ (q : Fin 3) (p : Placement), ∃ a b c d : Option (Fin 4),
      Distinct4 a b c d ∧ cherryPair q p a b = true ∧ cherryPair q p c d = true := by
  unfold Distinct4
  decide +kernel

theorem target_after_deletion :
    ∀ (q : Fin 3) (p : Placement) (r : Fin 3), displaysTarget q p r ↔ q = r := by
  unfold displaysTarget
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem partner_after_deletion :
    ∀ (q : Fin 3) (p : Placement) (i j : Fin 4),
      displaysPartner q p i j ↔ partner q p i = j := by
  unfold displaysPartner Distinct4
  decide +kernel

theorem partner_distinct :
    ∀ (q : Fin 3) (p : Placement) (i : Fin 4), partner q p i ≠ i := by
  decide +kernel

theorem placement_difference :
    ∀ (q r : Fin 3) (p t : Placement), q ≠ r →
      ∃ i : Fin 4, partner q p i ≠ partner r t i := by
  decide +kernel

theorem single_difference :
    ∀ (q r : Fin 3) (x i : Fin 4), q ≠ r →
      (partner q (some x) i ≠ partner r (some x) i ↔ i = x) := by
  decide +kernel

end ConfidenceQDS
