module

public import JointGall

@[expose] public section

namespace JointGallDraft

theorem arm_optimal_exists {X : Type*} [DecidableEq X]
    (f : X → Finset X → ℝ) :
    ∃ A : Finset X → ℝ, ∀ S, optimal f S (A S) := by
  exact JointGallProof.arm_optimal_exists f

theorem first_exit_recurrence {X : Type*} [DecidableEq X]
    (factor : X → Finset X → ℝ) (best : Finset X → ℝ)
    (nonnegative : ∀ a S, 0 ≤ factor a S)
    (opt : ∀ S, optimal factor S (best S))
    (S : Finset X) (nonempty : S.Nonempty) :
    (∀ a ∈ S, factor a (S.erase a) * best (S.erase a) ≤ best S) ∧
      ∃ a ∈ S, best S = factor a (S.erase a) * best (S.erase a) := by
  exact JointGallProof.first_exit_recurrence factor best nonnegative opt S nonempty

theorem complementary_arm_optimum {X : Type*} [DecidableEq X]
    (f₀ f₁ : X → Finset X → ℝ) (A₀ A₁ cross : Finset X → ℝ)
    (positive₀ : ∀ a S, 0 ≤ f₀ a S) (positive₁ : ∀ a S, 0 ≤ f₁ a S)
    (positiveCross : ∀ S, 0 ≤ cross S)
    (opt₀ : ∀ S, optimal f₀ S (A₀ S)) (opt₁ : ∀ S, optimal f₁ S (A₁ S))
    (all split : Finset X) (contained : split ⊆ all)
    (optSplit : ∀ S ⊆ all, cross S * A₀ S * A₁ (all \ S) ≤
      cross split * A₀ split * A₁ (all \ split)) :
    ∃ left right : List X, realizes split left ∧ realizes (all \ split) right ∧
      cross split * chainValue f₀ left * chainValue f₁ right =
        cross split * A₀ split * A₁ (all \ split) ∧
      ∀ S ⊆ all, ∀ l r, realizes S l → realizes (all \ S) r →
        cross S * chainValue f₀ l * chainValue f₁ r ≤
          cross split * chainValue f₀ left * chainValue f₁ right := by
  exact JointGallProof.complementary_arm_optimum f₀ f₁ A₀ A₁ cross positive₀ positive₁ positiveCross opt₀ opt₁ all split contained optSplit

theorem gall_optimum {X : Type*} [DecidableEq X]
    (f₀ f₁ : X → Finset X → ℝ) (cross : Finset X → ℝ)
    (positive₀ : ∀ a S, 0 ≤ f₀ a S) (positive₁ : ∀ a S, 0 ≤ f₁ a S)
    (positiveCross : ∀ S, 0 ≤ cross S) (all : Finset X) :
    ∃ split ⊆ all, ∃ l r, realizes split l ∧ realizes (all \ split) r ∧
      ∀ S ⊆ all, ∀ x y, realizes S x → realizes (all \ S) y →
        cross S * chainValue f₀ x * chainValue f₁ y ≤
          cross split * chainValue f₀ l * chainValue f₁ r := by
  exact JointGallProof.gall_optimum f₀ f₁ cross positive₀ positive₁ positiveCross all

theorem fixed_backbone_witness_ratio :
    (((1:ℚ)/30)^7 * ((29:ℚ)/60)^23 * ((14:ℚ)/15)^2) /
      (((1:ℚ)/30)^9 * ((29:ℚ)/60)^18 * ((14:ℚ)/15)^5) =
        (20511149:ℚ)/702464 := by
  exact JointGallProof.fixed_backbone_witness_ratio

theorem clipped_maximum (a b : ℕ) (l u x : ℝ)
    (pos : 0 < l) (hx : x ∈ Set.Icc l u) :
    let z := max l (min u ((a:ℝ)*(l+u)/(a+b)))
    z ∈ Set.Icc l u ∧ x^a * (l+u-x)^b ≤ z^a * (l+u-z)^b := by
  exact JointGallProof.clipped_maximum a b l u x pos hx

theorem critical_grid (M : ℕ) (epsilon gamma : ℝ) (a b : ℕ)
    (counts : a + b ≤ M) (hs : epsilon ∈ Set.Ioc (0:ℝ) 1)
    (hg : gamma ∈ Set.Icc (0:ℝ) 1) :
    ∃ i j : ℕ, i + j ≤ M ∧ ∃ g ∈ Set.Icc (0:ℝ) 1,
      (epsilon = 1 ∨ smooth epsilon g =
        max (epsilon/3) (min (smooth epsilon 1) ((i:ℝ)*(1-epsilon/3)/(i+j)))) ∧
      smooth epsilon gamma ^ a * smooth epsilon (1-gamma) ^ b ≤
        smooth epsilon g ^ a * smooth epsilon (1-g) ^ b := by
  exact JointGallProof.critical_grid M epsilon gamma a b counts hs hg

theorem finite_probability_upper_envelope
    (m₀ m₁ : Bool) (gamma t₀ t₁ eta : ℝ)
    (inheritance : gamma ∈ Set.Icc (0:ℝ) 1)
    (first : t₀ ∈ Set.Icc (0:ℝ) eta) (second : t₁ ∈ Set.Icc (0:ℝ) eta) :
    geneProbability m₀ m₁ gamma t₀ t₁ ≤
      saturatedProbability m₀ m₁ gamma + eta * (1 - saturatedProbability m₀ m₁ gamma)/3 := by
  exact JointGallProof.finite_probability_upper_envelope m₀ m₁ gamma t₀ t₁ eta inheritance first second

theorem score_product_upper {I : Type*} [Fintype I]
    (exact upper : I → ℝ) (c : I → ℕ)
    (nonneg : ∀ i, 0 ≤ exact i) (bound : ∀ i, exact i ≤ upper i) :
    (∏ i, exact i ^ c i) ≤ ∏ i, upper i ^ c i := by
  exact JointGallProof.score_product_upper exact upper c nonneg bound

theorem one_sided_gaps (m₀ m₁ : Bool) (gamma t₀ t₁ eta epsilon : ℝ)
    (inheritance : gamma ∈ Set.Icc (0:ℝ) 1)
    (first : t₀ ∈ Set.Icc (0:ℝ) eta) (second : t₁ ∈ Set.Icc (0:ℝ) eta)
    (tail : eta ≤ 1) (smoothing : epsilon ∈ Set.Ioc (0:ℝ) 1) :
    let a := Real.log (smooth epsilon (geneProbability m₀ m₁ gamma t₀ t₁))
    let b := Real.log (smooth epsilon (saturatedProbability m₀ m₁ gamma))
    a - b ≤ (1-epsilon)*eta/epsilon ∧ b - a ≤ 2*(1-epsilon)*eta/epsilon := by
  exact JointGallProof.one_sided_gaps m₀ m₁ gamma t₀ t₁ eta epsilon inheritance first second tail smoothing

theorem finite_smoothed_log_gap
    (m₀ m₁ : Bool) (gamma t₀ t₁ eta epsilon : ℝ)
    (inheritance : gamma ∈ Set.Icc (0:ℝ) 1)
    (first : t₀ ∈ Set.Icc (0:ℝ) eta) (second : t₁ ∈ Set.Icc (0:ℝ) eta)
    (tail : eta ≤ 1) (smoothing : epsilon ∈ Set.Ioc (0:ℝ) 1) :
    |Real.log (smooth epsilon (geneProbability m₀ m₁ gamma t₀ t₁)) -
      Real.log (smooth epsilon (saturatedProbability m₀ m₁ gamma))| ≤
        2*(1-epsilon)*eta/epsilon := by
  exact JointGallProof.finite_smoothed_log_gap m₀ m₁ gamma t₀ t₁ eta epsilon inheritance first second tail smoothing

theorem total_smoothed_log_gap {I : Type*} [Fintype I]
    (c finite limiting : I → ℝ) (D : ℝ)
    (counts : ∀ i, 0 ≤ c i)
    (uniform : ∀ i, |Real.log (finite i) - Real.log (limiting i)| ≤ D) :
    |logScore c finite - logScore c limiting| ≤ (∑ i, c i) * D := by
  exact JointGallProof.total_smoothed_log_gap c finite limiting D counts uniform

theorem finite_grid_regret (bestFinite chosenFinite bestLimit gridLimit error gridError : ℝ)
    (upper : bestFinite ≤ bestLimit + error)
    (grid : bestLimit ≤ gridLimit + gridError)
    (lower : gridLimit - error ≤ chosenFinite) :
    bestFinite - chosenFinite ≤ 2*error + gridError := by
  exact JointGallProof.finite_grid_regret bestFinite chosenFinite bestLimit gridLimit error gridError upper grid lower

theorem joint_regret (finite chosen bestLimit chosenLimit d gap : ℝ)
    (over : finite - bestLimit ≤ d)
    (discretization : bestLimit - chosenLimit ≤ gap)
    (under : chosenLimit - chosen ≤ 2*d) :
    finite - chosen ≤ 3*d + gap := by
  exact JointGallProof.joint_regret finite chosen bestLimit chosenLimit d gap over discretization under

theorem assembly_exact {V : Type*} [Fintype V] [DecidableEq V]
    (incoming outgoing : V → ℕ) (parents : V → Finset V) :
    directedNetwork incoming outgoing parents ↔
      ∃ rank : V → ℕ, assembly incoming outgoing parents rank := by
  exact JointGallProof.assembly_exact incoming outgoing parents

theorem finite_network_optimum {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    (incoming outgoing : V → ℕ)
    (allowed : (V → Finset V) → P → Prop) (score : (V → Finset V) → P → ℝ)
    (feasible : ∃ A p, directedNetwork incoming outgoing A ∧ allowed A p) :
    ∃ A p rank, assembly incoming outgoing A rank ∧ allowed A p ∧
      ∀ B q, directedNetwork incoming outgoing B → allowed B q → score B q ≤ score A p := by
  exact JointGallProof.finite_network_optimum incoming outgoing allowed score feasible

theorem switching_backbone {V : Type*} [Fintype V] [DecidableEq V]
    (incoming outgoing : V → ℕ) (parents : V → Finset V) (root : V)
    (net : directedNetwork incoming outgoing parents)
    (positive : ∀ v, v ≠ root → 0 < incoming v) :
    (∃ select : V → V, ∀ v, v ≠ root → select v ∈ parents v) ∧
    ∀ select : V → V, (∀ v, v ≠ root → select v ∈ parents v) →
      ∀ v, Relation.ReflTransGen (fun u w => w ≠ root ∧ select w = u) root v := by
  exact JointGallProof.switching_backbone incoming outgoing parents root net positive

theorem triplet_distribution {I E : Type*} (p : I → ℝ) (q : E → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1)
    (coins : List I) (paths : List Bool → List (Encounter E)) :
    (∀ u, triplet p q coins paths u ∈ Set.Icc (0:ℝ) 1) ∧
      ∑ u, triplet p q coins paths u = 1 := by
  exact JointGallProof.triplet_distribution p q hp hq coins paths

theorem hybrid_cherry :
    triplet (fun _ => 1/2) (fun _ => 1/2) [(),()] cherryPaths 0 = 17/24 ∧
    routed (fun _ => 1/2) 0 (cherryPaths [true,true]) = 5/6 ∧
    routed (fun _ => 1/2) 0 (cherryPaths [false,false]) = 5/6 := by
  exact JointGallProof.hybrid_cherry

theorem triplet_distance {I E : Type*} (p s : I → ℝ) (q : E → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1) (d : ℝ) (near : ∀ i, |p i - s i| ≤ d)
    (coins : List I) (paths : List Bool → List (Encounter E)) (u : Fin 3) :
    |triplet p q coins paths u - triplet s q coins paths u| ≤ coins.length*d := by
  exact JointGallProof.triplet_distance p s q hp hs hq d near coins paths u

theorem grid_log_score {T I E : Type*} [Fintype T] (c : T → ℝ) (hc : ∀ t, 0 ≤ c t)
    (p s : I → ℝ) (q : E → ℝ) (eps d : ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1) (hε : eps ∈ Set.Ioc (0:ℝ) 1)
    (hd : 0 ≤ d) (near : ∀ i, |p i - s i| ≤ d) (coins : List I)
    (paths : T → List Bool → List (Encounter E)) (out : T → Fin 3) :
    |logScore c (fun t => smooth eps (triplet p q coins (paths t) (out t))) -
      logScore c (fun t => smooth eps (triplet s q coins (paths t) (out t)))| ≤
      (∑ t, c t) * ((1-eps)*(3*(coins.length*d))/eps) := by
  exact JointGallProof.grid_log_score c hc p s q eps d hp hs hq hε hd near coins paths out

end JointGallDraft
