module
public import NetworkBalance.Flow
@[expose] public noncomputable section
namespace NetworkBalanceChallenge
open NetworkBalance Filter Topology
open scoped BigOperators

theorem entropy_scale (c : ℝ) (p : List ℝ) :
    H (p.map (c*·)) = c*H p - c*bit c*p.sum := by
  exact NetworkBalance.entropy_scale c p

theorem entropy_of_groups (p : Law) (h : ∀ row ∈ p, 0 < row.sum) :
    H p.flatten - H (p.map List.sum) =
      (p.map fun row => row.sum * H (row.map ((row.sum)⁻¹ * ·))).sum := by
  exact NetworkBalance.entropy_of_groups p h

theorem equal_endpoints_distinct_entropy :
    (law threeLeafTree).map List.sum = (law threeExitGall).map List.sum ∧
    score threeLeafTree = 0 ∧ score threeExitGall = 1/2 := by
  exact NetworkBalance.equal_endpoints_distinct_entropy

theorem slots_le_leaves (normal : Bool) {d : ℕ} (t : Shape d) (h : admissible normal t) :
    slots normal (galls t) ≤ (law t).length := by
  exact NetworkBalance.slots_le_leaves normal t h

theorem feasible (normal : Bool) (n r : ℕ) :
    (∃ (d : ℕ) (t : Shape d), admissible normal t ∧ (law t).length = n ∧ galls t = r) ↔
      slots normal r ≤ n := by
  exact NetworkBalance.feasible normal n r

theorem routes_mass {k : ℕ} (g : Net k) {d : ℕ} {x : Fin (k+1)} (hd : k ≤ x.val + d) :
    ((routes g d x).map (probability g)).sum = 1 := by
  exact NetworkBalance.routes_mass g hd

theorem cost_balance {k : ℕ} (g : Net k) (F : Fin (k+1) → ℝ) :
    ∑ v, visits g v * F v = F 0 + ∑ v, flow g v * ∑ y ∈ g.child v, F y := by
  exact NetworkBalance.cost_balance g F

theorem occupancy {k : ℕ} (g : Net k) (x : Fin (k+1)) :
    visits g x = (if x = 0 then 1 else 0) + ∑ y ∈ parents g x, flow g y := by
  exact NetworkBalance.occupancy g x

theorem visits_pos {k : ℕ} (g : Net k) (v : Fin (k+1)) : 0 < visits g v := by
  exact NetworkBalance.visits_pos g v

theorem forward_entropy {k : ℕ} (g : Net k) :
    H ((routesFrom g).map (probability g)) = forwardSum g := by
  exact NetworkBalance.forward_entropy g

theorem twoEntropySums {k : ℕ} (g : Net k) :
    R g = reverseSum g ∧ R g = forwardSum g - bTwo g := by
  exact NetworkBalance.twoEntropySums g

theorem zeroExactlyTrees {k : ℕ} (g : Net k) :
    0 ≤ R g ∧ (R g = 0 ↔ IsTree g) := by
  exact NetworkBalance.zeroExactlyTrees g

theorem sharpLocalBound {k : ℕ} (g : Net k) :
    R g ≤ reverseBound g ∧ (R g = reverseBound g ↔ EqualIncoming g) := by
  exact NetworkBalance.sharpLocalBound g

end NetworkBalanceChallenge
