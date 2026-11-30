import TripletHardness.Main

namespace TripletHardnessChallenge
open TripletHardness TripletHardness.Taxon

theorem four_scaffold_completion {A B C Z : Port}
    (h2 : portCompatible A B Z) (h4 : portCompatible A Z C)
    (h3 : portCompatible B Z A) (h7 : portCompatible C Z B) :
    portCompatible A B C ∧ portCompatible C Z A ∧ portCompatible B Z C := by
  exact TripletHardness.four_scaffold_completion h2 h4 h3 h7

theorem two_guard_interval (s : Bool) (i j : ℕ) (hij : i < j) (V : Port) :
    (portTriplet V (some (s,j)) (some (s,i)) ∧
      portTriplet (some (s,j)) none V) ↔
    ∃ k : ℕ, V = some (s,k) ∧ i < k ∧ k < j := by
  exact TripletHardness.two_guard_interval s i j hij V

theorem scaffold_gall {α : Type} (N : GallCode (Taxon α)) (h : Scaffold N) :
    ∃ d : Fin N.height, ∃ s t : Bool, ∃ i j k : ℕ,
      Before N d a b ∧ Before N d a c ∧ Before N d a z ∧ s ≠ t ∧ i < j ∧
      N.address a d = some (s,i) ∧ N.address b d = some (s,j) ∧
      N.address c d = some (t,k) ∧ N.address z d = none := by
  exact TripletHardness.scaffold_gall N h

theorem guarded_data_order {α : Type} (N : GallCode (Taxon α)) (h : Scaffold N) :
    ∃ r : α → ℕ, ∀ u v : α, Good N u → Good N v →
      Displays N z (var v) (var u) → r u < r v := by
  exact TripletHardness.guarded_data_order N h

theorem repair_injective {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (N : GallCode (Taxon (Fin n))) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      networkScore W N ≤ 8 * total W + orderScore W r := by
  exact TripletHardness.repair_injective hW N

theorem canonical_score {n : ℕ} (W : Weights n) (r : Fin n → ℕ) :
    networkScore W (canonical r) = 8 * total W + orderScore W r := by
  exact TripletHardness.canonical_score W r

theorem canonical_injective {n : ℕ} (r : Fin n → ℕ) :
    Function.Injective (canonical r).address := by
  exact TripletHardness.canonical_injective r

theorem orderOpt_attained_injective {n : ℕ} {W : Weights n} (hW : Nonnegative W) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ orderScore W r = orderOpt W := by
  exact TripletHardness.orderOpt_attained_injective hW

theorem exact_optimum {n : ℕ} {W : Weights n} (hW : Nonnegative W) :
    IsGreatest {q : ℚ | ∃ N : GallCode (Taxon (Fin n)), networkScore W N = q}
      (8 * total W + orderOpt W) := by
  exact TripletHardness.exact_optimum hW

theorem reduction_bounds {n : ℕ} {W : Weights n} (hW : Nonnegative W) (hdiag : Loopless W)
    (N : GallCode (Taxon (Fin n))) :
    8 * total W + orderOpt W ≤ 17 * orderOpt W ∧
    ∃ r : Fin n → ℕ, orderOpt W - orderScore W r ≤
      (8 * total W + orderOpt W) - networkScore W N := by
  exact TripletHardness.reduction_bounds hW hdiag N

theorem reduction_family_approximation {n : ℕ} {W : Weights n}
    (hW : Nonnegative W) (hdiag : Loopless W) :
    ∃ r : Fin n → ℕ, (17 / 18 : ℚ) * (8 * total W + orderOpt W) ≤
      networkScore W (canonical r) := by
  exact TripletHardness.reduction_family_approximation hW hdiag

theorem approximation_transfer {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (hdiag : Loopless W) (N : GallCode (Taxon (Fin n))) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * total W + orderOpt W) ≤ networkScore W N) :
    ∃ r : Fin n → ℕ, (1 - 17 * ε) * orderOpt W ≤ orderScore W r := by
  exact TripletHardness.approximation_transfer hW hdiag N ε hε hN

end TripletHardnessChallenge
