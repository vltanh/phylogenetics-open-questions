module
public import Mathlib
@[expose] public noncomputable section

namespace NetworkBalance

def bit (x : ℝ) := Real.log x / Real.log 2
def H (p : List ℝ) : ℝ := (p.map fun x => -x*bit x).sum

-- Topologically ordered finite adjacency, with vertex 0 as root.
structure Net (k : ℕ) where
  child : Fin (k+1) → Finset (Fin (k+1))
  increasing : ∀ v u, u ∈ child v → v < u
  rooted : ∀ v, Relation.ReflTransGen (fun a b => b ∈ child a) 0 v

variable {k : ℕ}
def parents (g : Net k) (v : Fin (k+1)) := Finset.univ.filter fun u => v ∈ g.child u
def leaves (g : Net k) := Finset.univ.filter fun u => (g.child u).card=0
def routes (g : Net k) : ℕ → Fin (k+1) → List (List (Fin (k+1)))
  | 0, v => if (g.child v).card=0 then [[v]] else []
  | d+1, v => if (g.child v).card=0 then [[v]]
              else (g.child v).toList.flatMap fun u => (routes g d u).map (v :: ·)
def routesFrom (g : Net k) := routes g (k+1) 0
def probability (g : Net k) (p : List (Fin (k+1))) : ℝ :=
  (p.dropLast.map fun u => (1:ℝ)/(g.child u).card).prod
def visits (g : Net k) (v : Fin (k+1)) : ℝ :=
  (((routesFrom g).filter (fun p => decide (v ∈ p))).map (probability g)).sum
def flow (g : Net k) (u : Fin (k+1)) := visits g u / (g.child u).card
def bTwo (g : Net k) := H ((leaves g).toList.map (visits g))
def R (g : Net k) := H ((routesFrom g).map (probability g)) - bTwo g
def reverseSum (g : Net k) : ℝ := ∑ v ∈ Finset.univ.erase (0:Fin (k+1)),
  visits g v * H ((parents g v).toList.map fun u => flow g u / visits g v)
def forwardSum (g : Net k) : ℝ := ∑ v : Fin (k+1), visits g v * bit (g.child v).card
def reverseBound (g : Net k) : ℝ := ∑ v ∈ Finset.univ.erase (0:Fin (k+1)), visits g v * bit (parents g v).card
def IsTree (g : Net k) := ∀ v, v ≠ 0 → (parents g v).card = 1
def EqualIncoming (g : Net k) := ∀ v u w, u ∈ parents g v → w ∈ parents g v → flow g u = flow g w
def reducedTree (g : Net k) := IsTree g ∧ ∀ v, (g.child v).card ≠ 1
def Star (g : Net k) := ∀ v, v≠0 → v ∈ g.child 0 ∧ (g.child v).card=0
def Comb (g : Net k) := reducedTree g ∧ ∀ v, v ∉ leaves g →
  (g.child v).card=2 ∧ ((g.child v).filter fun u => u ∉ leaves g).card ≤ 1
def maxDepth (g : Net k) (v : Fin (k+1)) :=
  ((((routesFrom g).filter (fun p => p.getLast? = some v)).map (fun p => p.length-1)).max?).getD 0
def Splus (g : Net k) : ℕ := ∑ v ∈ leaves g, maxDepth g v
def K (g : Net k) (lam : ℝ) := -(Splus g : ℝ)/(leaves g).card - lam*R g

-- Each attachment hangs off a bridge. Index 0 is the reticulation exit;
-- the next a,b slots are successive side exits around its two arms.
inductive Shape : ℕ → Type where
  | leaf {d} : Shape d
  | fork {d} (left right : Shape d) : Shape (d+1)
  | gall {d} (a b : ℕ) (sub : Fin (a+b+1) → Shape d) : Shape (d+1)

def admissible (normal : Bool) : {d : ℕ} → Shape d → Prop
  | _, .leaf => True
  | _, .fork x y => admissible normal x ∧ admissible normal y
  | _, .gall a b sub => 0 < a+b ∧ (normal = true → 0 < a ∧ 0 < b) ∧
    ∀ j, admissible normal (sub j)

def arm (i : ℕ) : ℝ := (1/2 : ℝ)^(i+1)
def branches (a b j : ℕ) : List ℝ :=
  if j=0 then [arm a, arm b] else if j≤a then [arm j] else [arm (j-a)]

-- One inner list is all complete path masses that terminate at the same leaf.
abbrev Law := List (List ℝ)
def attach (p : List ℝ) (l : Law) : Law := l.map fun row => p.flatMap fun x => row.map (x*·)
def law : {d : ℕ} → Shape d → Law
  | _, .leaf => [[1]]
  | _, .fork x y => attach [1/2] (law x) ++ attach [1/2] (law y)
  | _, .gall a b sub =>
      (List.ofFn fun j => attach (branches a b j.val) (law (sub j))).flatten

def score {d : ℕ} (t : Shape d) := H (law t).flatten - H ((law t).map List.sum)
def galls : {d : ℕ} → Shape d → ℕ
  | _, .leaf => 0
  | _, .fork x y => galls x + galls y
  | _, .gall _ _ sub => 1 + ∑ j, galls (sub j)
def exitWeights (normal : Bool) : List ℝ := if normal then [1/2,1/4,1/4] else [3/4,1/4]
def gain (normal : Bool) : ℝ := if normal then 1/2 else 3/4*H [2/3,1/3]
def splitStep (p : List ℝ) (state : ℝ × List ℝ) : ℝ × List ℝ :=
  let x := state.2.max?.getD 0
  (state.1+x, state.2.erase x ++ p.map (x*·))
def greedy (normal : Bool) (r : ℕ) : ℝ :=
  gain normal * ((splitStep (exitWeights normal))^[r] (0,[1])).1
def slots (normal : Bool) (r : ℕ) := 1+((exitWeights normal).length-1)*r

def threeLeafTree : Shape 2 := .fork .leaf (.fork .leaf .leaf)

def threeExitGall : Shape 1 := .gall 1 1 fun _ => .leaf

end NetworkBalance

namespace NetworkBalanceChallenge
open NetworkBalance Filter Topology
open scoped BigOperators

theorem entropy_scale (c : ℝ) (p : List ℝ) :
    H (p.map (c*·)) = c*H p - c*bit c*p.sum := by
  sorry

theorem entropy_of_groups (p : Law) (h : ∀ row ∈ p, 0 < row.sum) :
    H p.flatten - H (p.map List.sum) =
      (p.map fun row => row.sum * H (row.map ((row.sum)⁻¹ * ·))).sum := by
  sorry

theorem equal_endpoints_distinct_entropy :
    (law threeLeafTree).map List.sum = (law threeExitGall).map List.sum ∧
    score threeLeafTree = 0 ∧ score threeExitGall = 1/2 := by
  sorry

theorem slots_le_leaves (normal : Bool) {d : ℕ} (t : Shape d) (h : admissible normal t) :
    slots normal (galls t) ≤ (law t).length := by
  sorry

theorem feasible (normal : Bool) (n r : ℕ) :
    (∃ (d : ℕ) (t : Shape d), admissible normal t ∧ (law t).length = n ∧ galls t = r) ↔
      slots normal r ≤ n := by
  sorry

theorem routes_mass {k : ℕ} (g : Net k) {d : ℕ} {x : Fin (k+1)} (hd : k ≤ x.val + d) :
    ((routes g d x).map (probability g)).sum = 1 := by
  sorry

theorem cost_balance {k : ℕ} (g : Net k) (F : Fin (k+1) → ℝ) :
    ∑ v, visits g v * F v = F 0 + ∑ v, flow g v * ∑ y ∈ g.child v, F y := by
  sorry

theorem occupancy {k : ℕ} (g : Net k) (x : Fin (k+1)) :
    visits g x = (if x = 0 then 1 else 0) + ∑ y ∈ parents g x, flow g y := by
  sorry

theorem visits_pos {k : ℕ} (g : Net k) (v : Fin (k+1)) : 0 < visits g v := by
  sorry

theorem forward_entropy {k : ℕ} (g : Net k) :
    H ((routesFrom g).map (probability g)) = forwardSum g := by
  sorry

theorem twoEntropySums {k : ℕ} (g : Net k) :
    R g = reverseSum g ∧ R g = forwardSum g - bTwo g := by
  sorry

theorem zeroExactlyTrees {k : ℕ} (g : Net k) :
    0 ≤ R g ∧ (R g = 0 ↔ IsTree g) := by
  sorry

theorem sharpLocalBound {k : ℕ} (g : Net k) :
    R g ≤ reverseBound g ∧ (R g = reverseBound g ↔ EqualIncoming g) := by
  sorry

end NetworkBalanceChallenge
