module

public import WeightedSoftwired

@[expose] public section

namespace WeightedSoftwiredChallenge
open WeightedSoftwired
open scoped Classical

theorem rate_coordinates (r p : ℝ) (hr : 0 < r) :
    (0 ≤ p ∧ p ≤ 1 / r) ↔ 0 ≤ 1-r*p ∧ 1-r*p ≤ 1 := by
  exact WeightedSoftwired.rate_coordinates r p hr

theorem compose_rate (r p q : ℝ) :
    1 - r*(p+q-r*p*q) = (1-r*p)*(1-r*q) := by
  exact WeightedSoftwired.compose_rate r p q

theorem path_rate {E : Type*} {θ : E → ℝ} (h : validRates θ) (P : Finset E) :
    0 ≤ (∏ e ∈ P, θ e) ∧ (∏ e ∈ P, θ e) ≤ 1 := by
  exact WeightedSoftwired.path_rate h P

theorem branch_distribution {A : Type*} [Fintype A] [DecidableEq A] (p : ℝ) (f : A → ℝ) (s : A) :
    branch (1-alphabet A*p) f s =
      ∑ t, (if s = t then 1-(alphabet A-1)*p else p) * f t := by
  exact WeightedSoftwired.branch_distribution p f s

theorem branch_product {A : Type*} [Fintype A] [Nontrivial A] (a b : ℝ) (f : A → ℝ) :
    branch a (branch b f) = branch (a*b) f := by
  exact WeightedSoftwired.branch_product a b f

theorem pars_exists {A E : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (T : Display A E) : ∃ p, pars T p := by
  exact WeightedSoftwired.pars_exists T

theorem feasible_shape {A E : Type*} [DecidableEq A] (T : Display A E) (s : A) (n : ℕ) :
    feasible (shape T) s n ↔ feasible T s n := by
  exact WeightedSoftwired.feasible_shape T s n

theorem shape_scores {A E : Type*} [DecidableEq A] {B : Type*} [Fintype A] [Nonempty A] [DecidableEq E]
    (S : Finset B) (trees : B → Set (Display A E))
    (h : ∀ b ∈ S, (trees b).Nonempty ∧
      ∀ T ∈ trees b, embedded T ∧ observed T ∧ ∀ U ∈ trees b, shape T = shape U) :
    ∃ p : B → ℕ, represents S trees p := by
  exact WeightedSoftwired.shape_scores S trees h

theorem cover_copy {A E : Type*} [DecidableEq A] {T U : Display A E} [Fintype A] {f g : A → ℝ}
    (P : Finset E) (ht : Cover T f) (hu : Cover U g) :
    Cover (.attach T P U) (fun s => f s * g s) := by
  exact WeightedSoftwired.cover_copy P ht hu

theorem cover_reset {A E : Type*} [DecidableEq A] {T U : Display A E} [Fintype A] {f g : A → ℝ}
    [Nontrivial A] (P : Finset E) (ht : Cover T f) (hu : Cover U g) :
    Cover (.attach T P U) (fun s => f s * average g) := by
  exact WeightedSoftwired.cover_reset P ht hu

theorem cover_limit {A E : Type*} [DecidableEq A] {T : Display A E} [Fintype A] {f : A → ℝ} [Nontrivial A]
    (hobs : observed T) (p : ℕ) (hp : pars T p)
    (hc : Cover T f) : average f ≤ unitMass A ^ (p+1) := by
  exact WeightedSoftwired.cover_limit hobs p hp hc

theorem endpoint_cover {A E : Type*} [Fintype A] [DecidableEq A] [Nontrivial A] (T : Display A E)
    (θ : E → ℝ) (hθ : validRates θ)
    (w : A → ℝ) :
    ∃ g, Cover T g ∧ (∑ s, w s * conditional θ T s) ≤ ∑ s, w s * g s := by
  exact WeightedSoftwired.endpoint_cover T θ hθ w

theorem profile_upper {A E : Type*} [Fintype A] [DecidableEq A] [Nontrivial A] (T : Display A E)
    (hobs : observed T) (p : ℕ) (hp : pars T p)
    (θ : E → ℝ) (hθ : validRates θ) :
    probability T θ ≤ 1 / alphabet A ^ (p+1) := by
  exact WeightedSoftwired.profile_upper T hobs p hp θ hθ

theorem splice_rates {A E : Type*} [Fintype A] [DecidableEq A] [DecidableEq E] (T U : Display A E)
    (P : Finset E)
    (hemb : embedded (.attach T P U))
    {θ η : E → ℝ} (hθ : validRates θ) (hη : validRates η) (b : Bool) :
    ∃ ξ : E → ℝ, validRates ξ ∧ conditional ξ T = conditional θ T ∧
      conditional ξ U = conditional η U ∧ (∏ e ∈ P, ξ e) = (if b then 1 else 0) := by
  exact WeightedSoftwired.splice_rates T U P hemb hθ hη b

theorem assignment_lower {A E : Type*} [Fintype A] [DecidableEq A] [DecidableEq E] [Nontrivial A]
    (T : Display A E) (hemb : embedded T) (s : A) (n : ℕ)
    (h : feasible T s n) :
    ∃ θ : E → ℝ, validRates θ ∧ unitMass A ^ n ≤ conditional θ T s := by
  exact WeightedSoftwired.assignment_lower T hemb s n h

theorem tree_profile {A E : Type*} [Fintype A] [DecidableEq A] [DecidableEq E] [Nontrivial A]
    (T : Display A E) (hemb : embedded T) (hobs : observed T)
    (p : ℕ) (hp : pars T p) :
    (∀ θ, validRates θ → probability T θ ≤ 1 / alphabet A ^ (p+1)) ∧
      ∃ θ, validRates θ ∧ probability T θ = 1 / alphabet A ^ (p+1) := by
  exact WeightedSoftwired.tree_profile T hemb hobs p hp

theorem profile_transfer {α Θ : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    (L : α → Θ → ℝ) (r : ℝ) (hn : ∀ a ∈ S, 0 ≤ w a)
    (upper : ∀ a ∈ S, ∀ θ, L a θ ≤ 1 / r ^ (p a + 1))
    (attains : ∀ a ∈ S, ∃ θ, L a θ = 1 / r ^ (p a + 1))
    (a : α) (hbest : Best S (fun b => atom r (w b) (p b)) a) :
    (∀ b ∈ S, ∀ θ, w b * L b θ ≤ atom r (w a) (p a)) ∧
      ∃ θ, w a * L a θ = atom r (w a) (p a) := by
  exact WeightedSoftwired.profile_transfer S w p L r hn upper attains a hbest

theorem weighted_order {r u v : ℝ} (hr : 1 < r) (hu : 0 < u) (hv : 0 < v)
    (p q : ℕ) :
    atom r u p ≤ atom r v q ↔ cost r v q ≤ cost r u p := by
  exact WeightedSoftwired.weighted_order hr hu hv p q

theorem weighted_best_iff {α : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    {r : ℝ} (hr : 1 < r) (hn : ∀ a ∈ S, 0 ≤ w a)
    (hs : 0 < ∑ a ∈ S, w a) (a : α) :
    Best S (fun b => atom r (w b) (p b)) a ↔
      LeastCost (support S w) (fun b => cost r (w b) (p b)) a := by
  exact WeightedSoftwired.weighted_best_iff S w p hr hn hs a

theorem weighted_best_exists {α : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    {r : ℝ} (hr : 1 < r) (hn : ∀ a ∈ S, 0 ≤ w a)
    (hs : 0 < ∑ a ∈ S, w a) :
    ∃ a, Best S (fun b => atom r (w b) (p b)) a ∧
      LeastCost (support S w) (fun b => cost r (w b) (p b)) a := by
  exact WeightedSoftwired.weighted_best_exists S w p hr hn hs

theorem sequence_identity {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 < r)
    (w : ι → ℝ) (p : ι → ℕ) (hw : ∀ i ∈ I, 0 < w i) :
    sequenceLikelihood I r w p =
      Real.exp (-((sequenceCost I r w p + (I.card : ℝ)) * Real.log r)) := by
  exact WeightedSoftwired.sequence_identity I hr w p hw

theorem sequence_selection_optimal {ι α : Type*} (I : Finset ι) (S : ι → Finset α)
    {r : ℝ} (hr : 0 < r) (w : ι → α → ℝ) (p : ι → α → ℕ)
    (a b : ι → α) (hn : ∀ i ∈ I, ∀ t ∈ S i, 0 ≤ w i t)
    (ha : ∀ i ∈ I, Best (S i) (fun t => atom r (w i t) (p i t)) (a i))
    (hb : ∀ i ∈ I, b i ∈ S i) :
    sequenceLikelihood I r (fun i => w i (b i)) (fun i => p i (b i)) ≤
      sequenceLikelihood I r (fun i => w i (a i)) (fun i => p i (a i)) := by
  exact WeightedSoftwired.sequence_selection_optimal I S hr w p a b hn ha hb

theorem sequence_order {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 < r)
    (w v : ι → ℝ) (p q : ι → ℕ)
    (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ i ∈ I, 0 < v i) :
    sequenceLikelihood I r w p ≤ sequenceLikelihood I r v q ↔
      sequenceCost I r v q ≤ sequenceCost I r w p := by
  exact WeightedSoftwired.sequence_order I hr w v p q hw hv

theorem network_factors {A E B : Type*} [Fintype A] [DecidableEq A] [DecidableEq E] [Nontrivial A]
    (S : Finset B) (trees : B → Set (Display A E)) (p : B → ℕ)
    (hr : represents S trees p) (w : B → ℝ) (hw : ∀ b ∈ S, 0 ≤ w b)
    (b : B) (hb : b ∈ S) :
    (∀ T ∈ trees b, ∀ θ, validRates θ →
      w b * probability T θ ≤ atom (alphabet A) (w b) (p b)) ∧
    ∃ T ∈ trees b, ∃ θ, validRates θ ∧
      w b * probability T θ = atom (alphabet A) (w b) (p b) := by
  exact WeightedSoftwired.network_factors S trees p hr w hw b hb

theorem network_best_iff {A E B : Type*} [Fintype A] [DecidableEq A] [DecidableEq E] [Nontrivial A]
    (S : Finset B) (trees : B → Set (Display A E)) (p : B → ℕ)
    (hr : represents S trees p) (w : B → ℝ) (hw : ∀ b ∈ S, 0 ≤ w b)
    (hwpos : 0 < ∑ b ∈ S, w b) (a : B) :
    LeastCost (support S w) (fun b => cost (alphabet A) (w b) (p b)) a ↔
    a ∈ S ∧ ∃ T ∈ trees a, ∃ θ, validRates θ ∧
      ∀ b ∈ S, ∀ U ∈ trees b, ∀ η, validRates η →
        w b * probability U η ≤ w a * probability T θ := by
  exact WeightedSoftwired.network_best_iff S trees p hr w hw hwpos a

theorem alignment_profile {A E B : Type*} [Fintype A] [DecidableEq A] [DecidableEq E] [Nontrivial A]
    {ι : Type*} [Fintype ι]
    (S : Finset B) (trees : ι → B → Set (Display A E)) (p : ι → B → ℕ)
    (hr : ∀ i, represents S (trees i) (p i))
    (w : ι → B → ℝ) (hw : ∀ i b, b ∈ S → 0 ≤ w i b)
    (hwpos : ∀ i, 0 < ∑ b ∈ S, w i b) (a : ι → B)
    (ha : ∀ i, LeastCost (support S (w i))
      (fun b => cost (alphabet A) (w i b) (p i b)) (a i)) :
    ∃ (T : ι → Display A E) (θ : ι → E → ℝ),
      (∀ i, a i ∈ S ∧ T i ∈ trees i (a i) ∧ validRates (θ i)) ∧
      (∏ i, w i (a i) * probability (T i) (θ i)) =
        Real.exp (-((sequenceCost Finset.univ (alphabet A) (fun i => w i (a i))
          (fun i => p i (a i)) + Fintype.card ι) * Real.log (alphabet A))) ∧
      ∀ (b : ι → B) (U : ι → Display A E) (η : ι → E → ℝ),
        (∀ i, b i ∈ S ∧ U i ∈ trees i (b i) ∧ validRates (η i)) →
        (∏ i, w i (b i) * probability (U i) (η i)) ≤
          ∏ i, w i (a i) * probability (T i) (θ i) := by
  exact WeightedSoftwired.alignment_profile S trees p hr w hw hwpos a ha

theorem additive_forced {r u v a b : ℝ} (hr : 1 < r) (hu : 0 < u) (hv : 0 < v)
    (h : ∀ n p q : ℕ, 0 < n →
      ((p:ℝ) + n*a ≤ (q:ℝ) + n*b ↔ atom r (v^n) q ≤ atom r (u^n) p)) :
    a-b = Real.log v / Real.log r - Real.log u / Real.log r := by
  exact WeightedSoftwired.additive_forced hr hu hv h

theorem no_positive_scaling {r u v : ℝ} (hr : 1 < r) (hu : 0 < u) (huv : u < v) :
    ¬∃ a b : ℝ, ∀ p q : ℕ, 0 < p → 0 < q →
      (a * (p : ℝ) ≤ b * (q : ℝ) ↔ atom r v q ≤ atom r u p) := by
  exact WeightedSoftwired.no_positive_scaling hr hu huv

theorem no_multiplicative_scaling {r u v : ℝ} (hr : 0 < r) (hu : 0 < u)
    (huv : u < v) :
    ¬∃ a b : ℝ, ∀ p q : ℕ,
      a * (p : ℝ) ≤ b * (q : ℝ) ↔ atom r v q ≤ atom r u p := by
  exact WeightedSoftwired.no_multiplicative_scaling hr hu huv

theorem uniform_cost (r q : ℝ) (p : ℕ) :
    cost r (1 / q) p = (p : ℝ) + Real.log q / Real.log r := by
  exact WeightedSoftwired.uniform_cost r q p

theorem uniform_sequence_cost {ι : Type*} (I : Finset ι) (r q : ℝ) (p : ι → ℕ) :
    sequenceCost I r (fun _ => 1 / q) p =
      (∑ i ∈ I, (p i : ℝ)) + (I.card : ℝ) * (Real.log q / Real.log r) := by
  exact WeightedSoftwired.uniform_sequence_cost I r q p

theorem example_network_shape :
    BinaryNetworkOn exampleEdges 0 exampleLeaves ∧ reticulations exampleEdges = {4} := by
  exact WeightedSoftwired.example_network_shape

theorem example_switching_shape : ∀ b : Bool,
    (∀ e ∈ switchingEdges b, e.1.val < e.2.val) ∧
    indegree (switchingEdges b) 0 = 0 ∧
    (∀ v : Fin 9, v ≠ 0 → indegree (switchingEdges b) v = 1) ∧
    (∀ v : Fin 9, outdegree (switchingEdges b) v = 0 ↔ v ∈ exampleLeaves) := by
  exact WeightedSoftwired.example_switching_shape

theorem example_reduced_shape : ∀ b : Bool,
    BinaryNetworkOn (reducedEdges b) 0 {3, 4, 5, 6} ∧
      reticulations (reducedEdges b) = ∅ := by
  exact WeightedSoftwired.example_reduced_shape

theorem example_suppression : ∀ b : Bool,
    indegree (switchingEdges b) (if b then 1 else 3) = 1 ∧
    outdegree (switchingEdges b) (if b then 1 else 3) = 1 ∧
    indegree (suppress (switchingEdges b) (if b then 1 else 3)) 4 = 1 ∧
    outdegree (suppress (switchingEdges b) (if b then 1 else 3)) 4 = 1 ∧
    suppress (suppress (switchingEdges b) (if b then 1 else 3)) 4 =
      (reducedEdges b).image (fun e => (reducedEmbedding b e.1, reducedEmbedding b e.2)) ∧
    Function.Injective (reducedEmbedding b) ∧
    (∀ i : Fin 4, reducedEmbedding b ⟨i.val + 3, Nat.add_lt_add_right i.isLt 3⟩ =
      ⟨i.val + 5, Nat.add_lt_add_right i.isLt 5⟩) := by
  exact WeightedSoftwired.example_suppression

theorem example_nonisomorphic :
    ¬∃ f : Fin 7 ≃ Fin 7, RootedLeafIso (reducedEdges false) (reducedEdges true) f := by
  exact WeightedSoftwired.example_nonisomorphic

theorem example_parsimony_reduction : ∀ (b : Bool) (χ : Fin 4 → Bool),
    rawParsimony b χ = reducedParsimony b χ := by
  exact WeightedSoftwired.example_parsimony_reduction

theorem example_score_table :
    rawParsimony false chi = 1 ∧ rawParsimony true chi = 2 ∧
    rawParsimony false psi = 2 ∧ rawParsimony true psi = 1 := by
  exact WeightedSoftwired.example_score_table

theorem example_reversal :
    exampleSoft = 2 ∧ exampleTree = 3 ∧
    exampleLikelihood = (1 / 64 : ℚ) ∧ exampleTreeLikelihood = (1 / 32 : ℚ) ∧
    exampleSoft < exampleTree ∧ exampleLikelihood < exampleTreeLikelihood := by
  exact WeightedSoftwired.example_reversal

theorem example_reversal_all_lengths (k : ℕ) :
    (k + 1) * exampleSoft < (k + 1) * exampleTree ∧
      exampleLikelihood ^ (k + 1) < exampleTreeLikelihood ^ (k + 1) := by
  exact WeightedSoftwired.example_reversal_all_lengths k

theorem alphabet_invariance {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (code : Bool → A) (hi : Function.Injective code) (b : Bool) (χ : Fin 4 → Bool) :
    codedScore code b χ = reducedParsimony b χ := by
  exact WeightedSoftwired.alphabet_invariance code hi b χ

theorem coded_table {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (code : Bool → A) (hi : Function.Injective code) :
    codedScore code false chi = 1 ∧ codedScore code true chi = 2 ∧
    codedScore code false psi = 2 ∧ codedScore code true psi = 1 := by
  exact WeightedSoftwired.coded_table code hi

theorem paired_ratio {r u v : ℝ} (hr : 1 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    r^5 * pairedProfile r u v = max (max (u^2) (v^2)) (r*u*v) := by
  exact WeightedSoftwired.paired_ratio hr hu hv

theorem paired_comparison {r u v : ℝ} (hr : 1 < r) (hu : 0 < u) (hv : 0 < v)
    (hw : u+v=1) :
    (pairedProfile r u v < 1 / r^5 ↔ r*u*v < 1) ∧
    (pairedProfile r u v = 1 / r^5 ↔ r*u*v = 1) ∧
    (1 / r^5 < pairedProfile r u v ↔ 1 < r*u*v) := by
  exact WeightedSoftwired.paired_comparison hr hu hv hw

theorem binary_reversal {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : u+v=1) :
    pairedProfile 2 u v < 1/32 := by
  exact WeightedSoftwired.binary_reversal hu hv hw

theorem witness_routes {A : Type*} (b : Bool) (x : Fin 4 → A) :
    embedded (routed b x) ∧ observed (routed b x) ∧
      arcs (routed b x) = switchingEdges b := by
  exact WeightedSoftwired.witness_routes b x

theorem routed_feasible {A : Type*} [DecidableEq A] (b : Bool) (x : Fin 4 → A) (s : A) (n : ℕ) :
    feasible (routed b x) s n ↔ ∃ t u, routedCost b x s t u ≤ n := by
  exact WeightedSoftwired.routed_feasible b x s n

theorem routed_sum {A : Type*} [DecidableEq A] (b : Bool) (code : Bool → A) (χ : Fin 4 → Bool)
    (x : Fin 3 → A) :
    codedChanges b (codedExtension code χ x) =
      routedCost b (code ∘ χ) (x 0) (x 1) (x 2) := by
  exact WeightedSoftwired.routed_sum b code χ x

theorem routed_parsimony {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A] (b : Bool)
    (code : Bool → A) (χ : Fin 4 → Bool) :
    pars (routed b (code ∘ χ)) (codedScore code b χ) := by
  exact WeightedSoftwired.routed_parsimony b code χ

theorem routed_profile {A : Type*} [DecidableEq A] [Fintype A] [Nontrivial A] (b : Bool)
    (code : Bool → A) (hi : Function.Injective code) (χ : Fin 4 → Bool) :
    (∀ θ, validRates θ → probability (routed b (code ∘ χ)) θ ≤
      1 / alphabet A ^ (reducedParsimony b χ + 1)) ∧
    ∃ θ, validRates θ ∧ probability (routed b (code ∘ χ)) θ =
      1 / alphabet A ^ (reducedParsimony b χ + 1) := by
  exact WeightedSoftwired.routed_profile b code hi χ

theorem treeWeight_total {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) :
    (∑ t ∈ Ω.image d, treeWeight Ω d w t) = ∑ a ∈ Ω, w a := by
  exact WeightedSoftwired.treeWeight_total Ω d w

theorem aggregation_bound {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) (v : β → ℝ) (M : ℕ)
    (hn : ∀ a ∈ Ω, 0 ≤ w a) (hv : ∀ t ∈ Ω.image d, 0 ≤ v t)
    (hcard : ∀ t ∈ Ω.image d, (fibre Ω d t).card ≤ M)
    (a : α) (t : β)
    (ha : Best Ω (fun b => w b * v (d b)) a)
    (ht : Best (Ω.image d) (fun u => treeWeight Ω d w u * v u) t) :
    w a * v (d a) ≤ treeWeight Ω d w t * v t ∧
      treeWeight Ω d w t * v t ≤ (M : ℝ) * (w a * v (d a)) := by
  exact WeightedSoftwired.aggregation_bound Ω d w v M hn hv hcard a t ha ht

theorem constant_fibre_sharp (M : ℕ) (hM : 0 < M) :
    treeWeight (Finset.univ : Finset (Fin M)) (fun _ => ())
      (fun _ => 1 / (M : ℝ)) () = 1 ∧
      (M : ℝ) * (1 / (M : ℝ)) = 1 := by
  exact WeightedSoftwired.constant_fibre_sharp M hM

theorem free_weights_collapse {α : Type*} (S : Finset α) (p : α → ℕ)
    {r : ℝ} (hr : 0 < r) (a : α)
    (ha : Best S (fun b => atom r 1 (p b)) a) :
    (∀ w : α → ℝ, NormalizedWeights S w →
      ∀ b ∈ S, atom r (w b) (p b) ≤ atom r 1 (p a)) ∧
    NormalizedWeights S (pointWeight a) ∧
      atom r (pointWeight a a) (p a) = atom r 1 (p a) := by
  exact WeightedSoftwired.free_weights_collapse S p hr a ha

theorem empirical_normalized {ι B : Type*} [DecidableEq B] (I : Finset ι) (S : Finset B) (a : ι → B)
    (hi : I.Nonempty) (ha : ∀ i ∈ I, a i ∈ S) :
    NormalizedWeights S (frequencies I a) ∧ ∀ i ∈ I, 0 < frequencies I a (a i) := by
  exact WeightedSoftwired.empirical_normalized I S a hi ha

theorem empirical_ratio {ι B : Type*} [DecidableEq B] (I : Finset ι) (S : Finset B) (a : ι → B)
    (ha : ∀ i ∈ I, a i ∈ S) (w : B → ℝ) (hw : NormalizedWeights S w) :
    (∑ i ∈ I, w (a i) / frequencies I a (a i)) ≤ (I.card:ℝ) := by
  exact WeightedSoftwired.empirical_ratio I S a ha w hw

theorem shared_fit {ι B : Type*} [DecidableEq B] (I : Finset ι) (S : Finset B) (a : ι → B)
    (hi : I.Nonempty) (ha : ∀ i ∈ I, a i ∈ S) {r : ℝ} (hr : 1 < r)
    (p : ι → ℕ) (w : B → ℝ) (hw : NormalizedWeights S w) :
    sequenceLikelihood I r (fun i => w (a i)) p ≤
      sequenceLikelihood I r (fun i => frequencies I a (a i)) p ∧
    (sequenceLikelihood I r (fun i => w (a i)) p =
      sequenceLikelihood I r (fun i => frequencies I a (a i)) p ↔
      ∀ b ∈ S, w b = frequencies I a b) := by
  exact WeightedSoftwired.shared_fit I S a hi ha hr p w hw

theorem shared_penalty {ι B : Type*} [DecidableEq B] (I : Finset ι) (S : Finset B) (a : ι → B)
    (ha : ∀ i ∈ I, a i ∈ S) (r : ℝ) (p : ι → ℕ) :
    sharedCost I r a p =
      (∑ i ∈ I, (p i : ℝ)) -
      ∑ b ∈ S, (fibre I a b).card * (Real.log (frequencies I a b) / Real.log r) := by
  exact WeightedSoftwired.shared_penalty I S a ha r p

theorem joint_best {ι B : Type*} [DecidableEq B] (I : Finset ι) (S : Finset B) (hi : I.Nonempty)
    {r : ℝ} (hr : 1 < r) (p : ι → B → ℕ)
    (a : ι → B) (ha : ∀ i ∈ I, a i ∈ S) (w : B → ℝ) (hw : NormalizedWeights S w) :
    (∀ b : ι → B, (∀ i ∈ I, b i ∈ S) → ∀ v, NormalizedWeights S v →
       sequenceLikelihood I r (fun i => v (b i)) (fun i => p i (b i)) ≤
         sequenceLikelihood I r (fun i => w (a i)) (fun i => p i (a i))) ↔
    (∀ t ∈ S, w t = frequencies I a t) ∧
      ∀ b : ι → B, (∀ i ∈ I, b i ∈ S) →
        sharedCost I r a (fun i => p i (a i)) ≤ sharedCost I r b (fun i => p i (b i)) := by
  exact WeightedSoftwired.joint_best I S hi hr p a ha w hw

theorem tally_step {ι B : Type*} [DecidableEq B] [DecidableEq ι] (I : Finset ι) (i : ι) (hi : i ∉ I)
    (a : ι → B) (t : B) :
    (fibre (insert i I) a t).card =
      (fibre I a t).card + if a i = t then 1 else 0 := by
  exact WeightedSoftwired.tally_step I i hi a t

theorem tally_order {ι B : Type*} [DecidableEq B] (I : Finset ι) (S : Finset B) (a b : ι → B)
    (ha : ∀ i ∈ I, a i ∈ S) (hb : ∀ i ∈ I, b i ∈ S)
    (h : ∀ t ∈ S, (fibre I a t).card = (fibre I b t).card)
    (r : ℝ) (p q : ι → ℕ) :
    sharedCost I r a p ≤ sharedCost I r b q ↔
      (∑ i ∈ I, p i) ≤ ∑ i ∈ I, q i := by
  exact WeightedSoftwired.tally_order I S a b ha hb h r p q

end WeightedSoftwiredChallenge
