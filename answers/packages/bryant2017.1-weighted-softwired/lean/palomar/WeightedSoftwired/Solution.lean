import WeightedSoftwired.Main

noncomputable section

namespace WeightedSoftwiredChallenge

open WeightedSoftwired
open scoped BigOperators

theorem profile_transfer {α Θ : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    (L : α → Θ → ℝ) (r : ℝ) (hn : ∀ a ∈ S, 0 ≤ w a)
    (upper : ∀ a ∈ S, ∀ θ, L a θ ≤ 1 / r ^ (p a + 1))
    (attains : ∀ a ∈ S, ∃ θ, L a θ = 1 / r ^ (p a + 1))
    (a : α) (hbest : Best S (fun b => atom r (w b) (p b)) a) :
    (∀ b ∈ S, ∀ θ, w b * L b θ ≤ atom r (w a) (p a)) ∧
      ∃ θ, w a * L a θ = atom r (w a) (p a) := by
  exact WeightedSoftwired.profile_transfer (α := α) (Θ := Θ) (S := S) (w := w) (p := p) (L := L) (r := r) (hn := hn) (upper := upper) (attains := attains) (a := a) (hbest := hbest)

theorem weighted_order {r u v : ℝ} (hr : 1 < r) (hu : 0 < u) (hv : 0 < v)
    (p q : ℕ) :
    atom r u p ≤ atom r v q ↔ cost r v q ≤ cost r u p := by
  exact WeightedSoftwired.weighted_order (r := r) (u := u) (v := v) (hr := hr) (hu := hu) (hv := hv) (p := p) (q := q)

theorem weighted_best_iff {α : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    {r : ℝ} (hr : 1 < r) (hn : ∀ a ∈ S, 0 ≤ w a)
    (hs : 0 < ∑ a ∈ S, w a) (a : α) :
    Best S (fun b => atom r (w b) (p b)) a ↔
      LeastCost (support S w) (fun b => cost r (w b) (p b)) a := by
  exact WeightedSoftwired.weighted_best_iff (α := α) (S := S) (w := w) (p := p) (r := r) (hr := hr) (hn := hn) (hs := hs) (a := a)

theorem weighted_best_exists {α : Type*} (S : Finset α) (w : α → ℝ) (p : α → ℕ)
    {r : ℝ} (hr : 1 < r) (hn : ∀ a ∈ S, 0 ≤ w a)
    (hs : 0 < ∑ a ∈ S, w a) :
    ∃ a, Best S (fun b => atom r (w b) (p b)) a ∧
      LeastCost (support S w) (fun b => cost r (w b) (p b)) a := by
  exact WeightedSoftwired.weighted_best_exists (α := α) (S := S) (w := w) (p := p) (r := r) (hr := hr) (hn := hn) (hs := hs)

theorem sequence_identity {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 < r)
    (w : ι → ℝ) (p : ι → ℕ) (hw : ∀ i ∈ I, 0 < w i) :
    sequenceLikelihood I r w p =
      Real.exp (-((sequenceCost I r w p + (I.card : ℝ)) * Real.log r)) := by
  exact WeightedSoftwired.sequence_identity (ι := ι) (I := I) (r := r) (hr := hr) (w := w) (p := p) (hw := hw)

theorem sequence_selection_optimal {ι α : Type*} (I : Finset ι) (S : ι → Finset α)
    {r : ℝ} (hr : 0 < r) (w : ι → α → ℝ) (p : ι → α → ℕ)
    (a b : ι → α) (hn : ∀ i ∈ I, ∀ t ∈ S i, 0 ≤ w i t)
    (ha : ∀ i ∈ I, Best (S i) (fun t => atom r (w i t) (p i t)) (a i))
    (hb : ∀ i ∈ I, b i ∈ S i) :
    sequenceLikelihood I r (fun i => w i (b i)) (fun i => p i (b i)) ≤
      sequenceLikelihood I r (fun i => w i (a i)) (fun i => p i (a i)) := by
  exact WeightedSoftwired.sequence_selection_optimal (ι := ι) (α := α) (I := I) (S := S) (r := r) (hr := hr) (w := w) (p := p) (a := a) (b := b) (hn := hn) (ha := ha) (hb := hb)

theorem sequence_order {ι : Type*} (I : Finset ι) {r : ℝ} (hr : 1 < r)
    (w v : ι → ℝ) (p q : ι → ℕ)
    (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ i ∈ I, 0 < v i) :
    sequenceLikelihood I r w p ≤ sequenceLikelihood I r v q ↔
      sequenceCost I r v q ≤ sequenceCost I r w p := by
  exact WeightedSoftwired.sequence_order (ι := ι) (I := I) (r := r) (hr := hr) (w := w) (v := v) (p := p) (q := q) (hw := hw) (hv := hv)

theorem no_multiplicative_scaling {r u v : ℝ} (hr : 0 < r) (hu : 0 < u)
    (huv : u < v) :
    ¬∃ a b : ℝ, ∀ p q : ℕ,
      a * (p : ℝ) ≤ b * (q : ℝ) ↔ atom r v q ≤ atom r u p := by
  exact WeightedSoftwired.no_multiplicative_scaling (r := r) (u := u) (v := v) (hr := hr) (hu := hu) (huv := huv)

theorem uniform_cost (r q : ℝ) (p : ℕ) :
    cost r (1 / q) p = (p : ℝ) + Real.log q / Real.log r := by
  exact WeightedSoftwired.uniform_cost (r := r) (q := q) (p := p)

theorem uniform_sequence_cost {ι : Type*} (I : Finset ι) (r q : ℝ) (p : ι → ℕ) :
    sequenceCost I r (fun _ => 1 / q) p =
      (∑ i ∈ I, (p i : ℝ)) + (I.card : ℝ) * (Real.log q / Real.log r) := by
  exact WeightedSoftwired.uniform_sequence_cost (ι := ι) (I := I) (r := r) (q := q) (p := p)

theorem free_weights_collapse {α : Type*} (S : Finset α) (p : α → ℕ)
    {r : ℝ} (hr : 0 < r) (a : α)
    (ha : Best S (fun b => atom r 1 (p b)) a) :
    (∀ w : α → ℝ, NormalizedWeights S w →
      ∀ b ∈ S, atom r (w b) (p b) ≤ atom r 1 (p a)) ∧
    NormalizedWeights S (pointWeight a) ∧
      atom r (pointWeight a a) (p a) = atom r 1 (p a) := by
  exact WeightedSoftwired.free_weights_collapse (α := α) (S := S) (p := p) (r := r) (hr := hr) (a := a) (ha := ha)

theorem treeWeight_total {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) :
    (∑ t ∈ Ω.image d, treeWeight Ω d w t) = ∑ a ∈ Ω, w a := by
  exact WeightedSoftwired.treeWeight_total (α := α) (β := β) (Ω := Ω) (d := d) (w := w)

theorem aggregation_bound {α β : Type*} [DecidableEq β] (Ω : Finset α)
    (d : α → β) (w : α → ℝ) (v : β → ℝ) (M : ℕ)
    (hn : ∀ a ∈ Ω, 0 ≤ w a) (hv : ∀ t ∈ Ω.image d, 0 ≤ v t)
    (hcard : ∀ t ∈ Ω.image d, (fibre Ω d t).card ≤ M)
    (a : α) (t : β)
    (ha : Best Ω (fun b => w b * v (d b)) a)
    (ht : Best (Ω.image d) (fun u => treeWeight Ω d w u * v u) t) :
    w a * v (d a) ≤ treeWeight Ω d w t * v t ∧
      treeWeight Ω d w t * v t ≤ (M : ℝ) * (w a * v (d a)) := by
  exact WeightedSoftwired.aggregation_bound (α := α) (β := β) (Ω := Ω) (d := d) (w := w) (v := v) (M := M) (hn := hn) (hv := hv) (hcard := hcard) (a := a) (t := t) (ha := ha) (ht := ht)

theorem constant_fibre_sharp (M : ℕ) (hM : 0 < M) :
    treeWeight (Finset.univ : Finset (Fin M)) (fun _ => ())
      (fun _ => 1 / (M : ℝ)) () = 1 ∧
      (M : ℝ) * (1 / (M : ℝ)) = 1 := by
  exact WeightedSoftwired.constant_fibre_sharp (M := M) (hM := hM)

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
    (∀ i : Fin 4, reducedEmbedding b ⟨i.val + 3, by omega⟩ = ⟨i.val + 5, by omega⟩) := by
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
  exact WeightedSoftwired.example_reversal_all_lengths (k := k)

end WeightedSoftwiredChallenge
