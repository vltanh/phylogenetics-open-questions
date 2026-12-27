module

public import SplitHexagon.Space

set_option maxRecDepth 65536
set_option maxHeartbeats 0

@[expose] public section
namespace SplitHexagon

theorem greedy : ∀ m : Mode, ∀ a b : Node,
    active m a = true → active m b = true → a ≠ b →
    ∃ c : Node, adjacent m a c = true ∧ active m c = true ∧
      ham a b = ham c b + 1 := by
  decide +kernel

theorem edge_cost : ∀ m : Mode, ∀ a b : Node, adjacent m a b = true →
    ∀ c : Node, ham a c ≤ ham b c + 1 := by
  decide +kernel

theorem five_failure : fiveHam 1 4 = 1 ∧
    (∀ c, fiveColoredEdge false c 1 4 = false) ∧
    fiveColoredEdge true 0 1 4 = true := by
  decide

theorem node_codes : (∀ a b : Node, (∀ c, side c a = side c b) → a = b) ∧
    (∀ a : Node, ham a a = 0) ∧ (∀ m : Mode, active m 0 = true) ∧
    (∀ m n : Mode, (∀ a, active m a = active n a) → m = n) := by
  decide +kernel

end SplitHexagon
