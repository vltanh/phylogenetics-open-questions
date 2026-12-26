module

public import ReconciliationUncertainty.Main

@[expose] public noncomputable section

namespace ReconciliationUncertaintyChallenge

open ReconciliationUncertainty ReconciliationUncertainty.Tree Finset

theorem crossing_exposure {α : Type} [DecidableEq α] (P : Law α) (X : Finset α)
    (stem : Bool) :
    avg P (fun G => directCrossings G X stem) = exposure P stem X := by
  exact ReconciliationUncertainty.crossing_exposure P X stem

theorem mapping_at_split {α : Type} [DecidableEq α] (S : ReconciliationUncertainty.Tree α)
    (hs : (leaves S).Nodup) (X Y : Finset α) (h : (X, Y) ∈ localSplits S)
    (C : Finset α) (ne : C.Nonempty) (cov : C ⊆ support S) :
    mapping S C = X ∪ Y ↔ C ⊆ X ∪ Y ∧ ¬ C ⊆ X ∧ ¬ C ⊆ Y := by
  exact ReconciliationUncertainty.mapping_at_split S hs X Y h C ne cov

theorem spec_at_split {α : Type} [DecidableEq α] (S : ReconciliationUncertainty.Tree α)
    (hs : (leaves S).Nodup) (X Y : Finset α) (h : (X, Y) ∈ localSplits S)
    (a b : Finset α) (ha : a.Nonempty) (hb : b.Nonempty) (cov : a ∪ b ⊆ support S) :
    mapping S (a ∪ b) = X ∪ Y ∧ localDup S a b = false ↔
      (a ⊆ X ∧ b ⊆ Y) ∨ (b ⊆ X ∧ a ⊆ Y) := by
  exact ReconciliationUncertainty.spec_at_split S hs X Y h a b ha hb cov

theorem local_event_counts {α : Type} [DecidableEq α] (P : Law α)
    (S : ReconciliationUncertainty.Tree α) (hS : (leaves S).Nodup)
    (hcover : ∀ p ∈ P, support p.2 ⊆ support S)
    (X Y : Finset α) (split : (X, Y) ∈ localSplits S) (stem : Bool) :
    avg P (fun G => directCrossings G X stem) = exposure P stem X ∧
    avg P (fun G => directCrossings G Y stem) = exposure P stem Y ∧
    avg P (fun G => (directSpecAt S G (X ∪ Y) : ℝ)) = speciations P X Y ∧
    avg P (fun G => (directDupAt S G (X ∪ Y) : ℝ)) =
      internalWithin P (X ∪ Y) - internalWithin P X - internalWithin P Y - speciations P X Y := by
  exact ReconciliationUncertainty.local_event_counts P S hS hcover X Y split stem

theorem leaf_duplications {α : Type} [DecidableEq α] (P : Law α)
    (S : ReconciliationUncertainty.Tree α) (hcover : ∀ p ∈ P, support p.2 ⊆ support S) (x : α) :
    avg P (fun G => (directDupAt S G {x} : ℝ)) = internalWithin P {x} := by
  exact ReconciliationUncertainty.leaf_duplications P S hcover x

theorem speciation_le_crossings {α : Type} [DecidableEq α] (S G : ReconciliationUncertainty.Tree α)
    (hs : (leaves S).Nodup) (cov : support G ⊆ support S)
    (X Y : Finset α) (h : (X, Y) ∈ localSplits S) (U : Finset α)
    (side : U = X ∨ U = Y) (stem : Bool) :
    (directSpecAt S G (X ∪ Y) : ℝ) ≤ directCrossings G U stem := by
  exact ReconciliationUncertainty.speciation_le_crossings S G hs cov X Y h U side stem

theorem sister_losses {α : Type} [DecidableEq α] (P : Law α)
    (S : ReconciliationUncertainty.Tree α) (hS : (leaves S).Nodup)
    (hcover : ∀ p ∈ P, support p.2 ⊆ support S)
    (X Y : Finset α) (split : (X, Y) ∈ localSplits S) (stem : Bool) :
    avg P (fun G => directCrossings G Y stem - (directSpecAt S G (X ∪ Y) : ℝ)) =
      exposure P stem Y - speciations P X Y ∧
    avg P (fun G => directCrossings G X stem - (directSpecAt S G (X ∪ Y) : ℝ)) =
      exposure P stem X - speciations P X Y := by
  exact ReconciliationUncertainty.sister_losses P S hS hcover X Y split stem

theorem expected_factorization {α β : Type} [DecidableEq β] (P : Law α) (σ : α → β)
    (S : ReconciliationUncertainty.Tree β) (_hα : ∀ p ∈ P, (leaves p.2).Nodup)
    (hS : (leaves S).Nodup) (hcover : ∀ p ∈ P, support (project σ p.2) ⊆ support S)
    (stem : Bool) (d l : ℝ) :
    avg P (fun G => directCost S (project σ G) stem d l) =
      expectedCost (P.map fun p => (p.1, project σ p.2)) stem d l S := by
  exact ReconciliationUncertainty.expected_factorization P σ S _hα hS hcover stem d l

theorem merge_optima {α : Type} [DecidableEq α] (P : Law α) (stem : Bool) (d l : ℝ)
    (allow : Finset α → Finset α → Prop) (X Y : Finset α)
    (a b : ReconciliationUncertainty.Tree α) (ha : admissible allow X a) (hb : admissible allow Y b)
    (hdisjoint : Disjoint X Y) (hallow : allow X Y)
    (optimalA : ∀ t, admissible allow X t → expectedCost P stem d l a ≤ expectedCost P stem d l t)
    (optimalB : ∀ t, admissible allow Y t → expectedCost P stem d l b ≤ expectedCost P stem d l t) :
    admissible allow (X ∪ Y) (node a b) ∧
    (∀ u v, admissible allow X u → admissible allow Y v →
      expectedCost P stem d l (node a b) ≤ expectedCost P stem d l (node u v)) := by
  exact ReconciliationUncertainty.merge_optima P stem d l allow X Y a b ha hb hdisjoint hallow optimalA optimalB

theorem certified_optimum {α : Type} [DecidableEq α] (P : Law α) (stem : Bool) (d l : ℝ)
    (allow : Finset α → Finset α → Prop) (F : Finset α → ℝ)
    (base : ∀ x, F {x} = 0)
    (step : ∀ X Y, allow X Y → F (X ∪ Y) ≤ F X + F Y + splitWeight P stem d l X Y)
    (T : ReconciliationUncertainty.Tree α) (C : Finset α) (valid : admissible allow C T) :
    d * internalWithin P C + F C ≤ expectedCost P stem d l T ∧
    (d * internalWithin P C + F C = expectedCost P stem d l T ↔
      ∀ p ∈ localSplits T, F (p.1 ∪ p.2) = F p.1 + F p.2 + splitWeight P stem d l p.1 p.2) := by
  exact ReconciliationUncertainty.certified_optimum P stem d l allow F base step T C valid

theorem conditional_marginals {α : Type} [Fintype α] [DecidableEq α] (P : Law α)
    (norm : (P.map Prod.fst).sum = 1)
    (nonneg : ∀ p ∈ P, 0 ≤ p.1)
    (full : ∀ p ∈ P, (leaves p.2).Nodup ∧ support p.2 = Finset.univ)
    (C : Finset α) (hC : C.Nonempty) :
    cladeFlow P (Fintype.card α) C = cladeMass P C := by
  exact ReconciliationUncertainty.conditional_marginals P norm nonneg full C hC

theorem conditional_split_marginals {α : Type} [Fintype α] [DecidableEq α] (P : Law α)
    (norm : (P.map Prod.fst).sum = 1)
    (nonneg : ∀ p ∈ P, 0 ≤ p.1)
    (full : ∀ p ∈ P, (leaves p.2).Nodup ∧ support p.2 = Finset.univ)
    (A B : Finset α) (ne : (A ∪ B).Nonempty) :
    cladeFlow P (Fintype.card α) (A ∪ B) * branchProbability P A B = splitMass P A B := by
  exact ReconciliationUncertainty.conditional_split_marginals P norm nonneg full A B ne

theorem conditional_nonnegative {α : Type} [DecidableEq α] (P : Law α)
    (nonneg : ∀ p ∈ P, 0 ≤ p.1) (A B : Finset α) :
    0 ≤ branchProbability P A B := by
  exact ReconciliationUncertainty.conditional_nonnegative P nonneg A B

theorem conditional_normalization {α : Type} [Fintype α] [DecidableEq α] (P : Law α)
    (nd : ∀ p ∈ P, (leaves p.2).Nodup)
    (C : Finset α) (large : 1 < C.card) (x : α) (hx : x ∈ C)
    (pos : 0 < cladeMass P C) :
    (∑ A ∈ Finset.univ.filter (fun A => A ⊂ C ∧ x ∈ A), branchProbability P A (C \ A)) = 1 := by
  exact ReconciliationUncertainty.conditional_normalization P nd C large x hx pos

theorem conditional_law_marginals {α : Type} [Fintype α] [DecidableEq α] (P Q : Law α)
    (normP : (P.map Prod.fst).sum = 1) (normQ : (Q.map Prod.fst).sum = 1)
    (nnP : ∀ p ∈ P, 0 ≤ p.1) (nnQ : ∀ p ∈ Q, 0 ≤ p.1)
    (fullP : ∀ p ∈ P, (leaves p.2).Nodup ∧ support p.2 = Finset.univ)
    (fullQ : ∀ p ∈ Q, (leaves p.2).Nodup ∧ support p.2 = Finset.univ)
    (rule : ∀ A B : Finset α, A.Nonempty → B.Nonempty → Disjoint A B →
      0 < cladeMass Q (A ∪ B) → branchProbability Q A B = branchProbability P A B) :
    (∀ C : Finset α, C.Nonempty → cladeMass Q C = cladeMass P C) ∧
    (∀ A B, splitMass Q A B = splitMass P A B) := by
  exact ReconciliationUncertainty.conditional_law_marginals P Q normP normQ nnP nnQ fullP fullQ rule

theorem preserves_split_score {α : Type} [DecidableEq α] (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (f : Finset α × Finset α → ℝ) (symm : ∀ a b, f (a,b) = f (b,a)) :
    avg P (fun G => ((localSplits G).map f).sum) =
      avg Q (fun G => ((localSplits G).map f).sum) := by
  exact ReconciliationUncertainty.preserves_split_score P Q same f symm

theorem preserves_direct_cost {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : ReconciliationUncertainty.Tree β) (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (stem : Bool) (d l : ℝ)
    (roots : stem = false ∨ ((P.map Prod.fst).sum = (Q.map Prod.fst).sum ∧
      ∃ L, ∀ p ∈ P ++ Q, support p.2 = L)) :
    avg P (fun G => directCost S (project σ G) stem d l) =
      avg Q (fun G => directCost S (project σ G) stem d l) := by
  exact ReconciliationUncertainty.preserves_direct_cost σ S P Q same stem d l roots

theorem root_score_residual {α : Type} [DecidableEq α] (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B) (g : Finset α → ℝ) :
    avg P (fun G => g (support G)) - avg Q (fun G => g (support G)) =
      avg P (fun G => if (support G).card = 1 then g (support G) else 0) -
      avg Q (fun G => if (support G).card = 1 then g (support G) else 0) := by
  exact ReconciliationUncertainty.root_score_residual P Q same g

theorem direct_cost_residual {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : ReconciliationUncertainty.Tree β) (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (stem : Bool) (d l : ℝ) :
    let K := fun G : ReconciliationUncertainty.Tree α =>
      if (support G).card = 1 ∧ stem = true then
        l * (mappedDepth S ((support G).image σ) : ℝ) else 0
    avg P (fun G => directCost S (project σ G) stem d l) -
      avg Q (fun G => directCost S (project σ G) stem d l) =
      avg P K - avg Q K := by
  exact ReconciliationUncertainty.direct_cost_residual σ S P Q same stem d l

theorem preserves_nonsingleton_cost {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : ReconciliationUncertainty.Tree β) (P Q : Law α)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (multiple : ∀ p ∈ P ++ Q, 1 < (support p.2).card)
    (stem : Bool) (d l : ℝ) :
    avg P (fun G => directCost S (project σ G) stem d l) =
      avg Q (fun G => directCost S (project σ G) stem d l) := by
  exact ReconciliationUncertainty.preserves_nonsingleton_cost σ S P Q same multiple stem d l

theorem singleton_stem_gap :
    let S := node (node (leaf (0 : Fin 3)) (leaf 1)) (leaf 2)
    let P : Law (Fin 3) := [(1, leaf 0)]
    let Q : Law (Fin 3) := [(1, leaf 2)]
    (∀ A B, splitMass P A B = splitMass Q A B) ∧
      avg P (fun G => directCost S G true 1 1) = 2 ∧
      avg Q (fun G => directCost S G true 1 1) = 1 := by
  exact ReconciliationUncertainty.singleton_stem_gap

theorem preserves_orthology {α β : Type} [DecidableEq α] [DecidableEq β]
    (σ : α → β) (S : ReconciliationUncertainty.Tree β) (P Q : Law α)
    (pValid : validCopies S P σ) (qValid : validCopies S Q σ)
    (same : ∀ A B, splitMass P A B = splitMass Q A B)
    (x y : α) (different : x ≠ y) :
    orthology σ S P x y = orthology σ S Q x y := by
  exact ReconciliationUncertainty.preserves_orthology σ S P Q pValid qValid same x y different

theorem cost_variance_example :
    (∀ A B, splitMass correlated A B = splitMass anticorrelated A B ∧
      splitMass correlated A B = splitMass independent A B) ∧
    avg correlated (fun G => directCost host G false 1 1) = 4 ∧
    avg anticorrelated (fun G => directCost host G false 1 1) = 4 ∧
    avg independent (fun G => directCost host G false 1 1) = 4 ∧
    variance correlated = 16 ∧ variance anticorrelated = 0 ∧ variance independent = 8 := by
  exact ReconciliationUncertainty.cost_variance_example

theorem event_totals_cost {β : Type} [DecidableEq β] (S G : ReconciliationUncertainty.Tree β)
    (stem : Bool) (d l : ℝ) :
    directCost S G stem d l =
      d * (duplicationTotal S G : ℝ) + l * (lossTotal S G stem : ℝ) := by
  exact ReconciliationUncertainty.event_totals_cost S G stem d l

theorem pgf_singleton {α β : Type} [DecidableEq β] (σ : α → β) (S : ReconciliationUncertainty.Tree β)
    (x : α) (z w : ℝ) :
    eventPGF σ S [(1, leaf x)] false z w = 1 := by
  exact ReconciliationUncertainty.pgf_singleton σ S x z w

theorem pgf_stem {α β : Type} [DecidableEq α] [DecidableEq β] (σ : α → β)
    (S : ReconciliationUncertainty.Tree β) (P : Law α) (C : Finset α) (full : ∀ p ∈ P, support p.2 = C)
    (z w : ℝ) :
    eventPGF σ S P true z w =
      w ^ mappedDepth S (C.image σ) * eventPGF σ S P false z w := by
  exact ReconciliationUncertainty.pgf_stem σ S P C full z w

theorem pgf_join {α β : Type} [DecidableEq α] [DecidableEq β] (σ : α → β)
    (S : ReconciliationUncertainty.Tree β) (P Q : Law α) (A B : Finset α)
    (left : ∀ p ∈ P, support p.2 = A) (right : ∀ q ∈ Q, support q.2 = B)
    (z w : ℝ) :
    eventPGF σ S (independentJoin P Q) false z w =
      z ^ (if localDup S (A.image σ) (B.image σ) then 1 else 0 : ℕ) *
      w ^ localLoss S (A.image σ) (B.image σ) *
      eventPGF σ S P false z w * eventPGF σ S Q false z w := by
  exact ReconciliationUncertainty.pgf_join σ S P Q A B left right z w

theorem pgf_expansion {α β : Type} [DecidableEq α] [DecidableEq β] (σ : α → β)
    (S : ReconciliationUncertainty.Tree β) (P : Law α) (C : Finset α) (lefts : Finset (Finset α))
    (child : Finset α → Law α) (full : ∀ A, ∀ p ∈ child A, support p.2 = A)
    (z w : ℝ) :
    eventPGF σ S (splitExpansion P C lefts child) false z w =
      ∑ A ∈ lefts, branchProbability P A (C \ A) *
        z ^ (if localDup S (A.image σ) ((C \ A).image σ) then 1 else 0 : ℕ) *
        w ^ localLoss S (A.image σ) ((C \ A).image σ) *
        eventPGF σ S (child A) false z w * eventPGF σ S (child (C \ A)) false z w := by
  exact ReconciliationUncertainty.pgf_expansion σ S P C lefts child full z w

theorem posterior_normalization {α : Type} [DecidableEq α] (p : Finset α → Finset α → ℝ)
    (u I : Finset α → ℝ) (C : Finset α) (splits : Finset (Finset α × Finset α))
    (partition : ∀ e ∈ splits, e.1 ∪ e.2 = C)
    (pos : 0 < I C)
    (inside : I C = u C * ∑ e ∈ splits, p e.1 e.2 * I e.1 * I e.2) :
    (∑ e ∈ splits, posteriorSplit p u I e.1 e.2) = 1 := by
  exact ReconciliationUncertainty.posterior_normalization p u I C splits partition pos inside

theorem posterior_nonnegative {α : Type} [DecidableEq α] (p : Finset α → Finset α → ℝ)
    (u I : Finset α → ℝ) (A B : Finset α)
    (prior : 0 ≤ p A B) (evidence : 0 ≤ u (A ∪ B))
    (left : 0 ≤ I A) (right : 0 ≤ I B) (parent : 0 ≤ I (A ∪ B)) :
    0 ≤ posteriorSplit p u I A B := by
  exact ReconciliationUncertainty.posterior_nonnegative p u I A B prior evidence left right parent

theorem posterior_telescope {α : Type} [DecidableEq α] (p : Finset α → Finset α → ℝ)
    (u I : Finset α → ℝ) (G : ReconciliationUncertainty.Tree α) (nd : (leaves G).Nodup)
    (leafValue : ∀ x, I {x} = u {x})
    (pos : ∀ C ∈ clades G, 0 < I C) :
    splitProduct (posteriorSplit p u I) G =
      splitProduct p G * (∏ C ∈ (clades G).toFinset, u C) / I (support G) := by
  exact ReconciliationUncertainty.posterior_telescope p u I G nd leafValue pos

theorem call_weight_positive {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (C : Finset α) :
    0 < callWeight panel test observed s f C := by
  exact ReconciliationUncertainty.call_weight_positive panel test observed s f sensitivity falsePositive C

theorem call_likelihood_ratio {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (G : ReconciliationUncertainty.Tree α) :
    0 < absentLikelihood panel observed f ∧ 0 < callLikelihood panel test observed s f G ∧
    callLikelihood panel test observed s f G / absentLikelihood panel observed f =
      ∏ C ∈ (clades G).toFinset, callWeight panel test observed s f C := by
  exact ReconciliationUncertainty.call_likelihood_ratio panel test observed s f sensitivity falsePositive G

theorem noisy_tree_posterior {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (p : Finset α → Finset α → ℝ) (I : Finset α → ℝ) (G : ReconciliationUncertainty.Tree α) (nd : (leaves G).Nodup)
    (leafValue : ∀ x, I {x} = callWeight panel test observed s f {x})
    (pos : ∀ C ∈ clades G, 0 < I C) :
    splitProduct (posteriorSplit p (callWeight panel test observed s f) I) G =
      splitProduct p G * callLikelihood panel test observed s f G /
        (absentLikelihood panel observed f * I (support G)) := by
  exact ReconciliationUncertainty.noisy_tree_posterior panel test observed s f sensitivity falsePositive p I G nd leafValue pos

theorem noisy_evidence {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (p : Finset α → Finset α → ℝ) (I : Finset α → ℝ)
    (trees : List (ReconciliationUncertainty.Tree α)) (L : Finset α)
    (valid : ∀ G ∈ trees, (leaves G).Nodup ∧ support G = L)
    (leafValue : ∀ x, I {x} = callWeight panel test observed s f {x})
    (pos : ∀ G ∈ trees, ∀ C ∈ clades G, 0 < I C)
    (priorNonneg : ∀ G ∈ trees, 0 ≤ splitProduct p G)
    (priorNorm : (trees.map (splitProduct p)).sum = 1)
    (postNorm : (trees.map (splitProduct
      (posteriorSplit p (callWeight panel test observed s f) I))).sum = 1) :
    let P : Law α := trees.map fun G => (splitProduct p G, G)
    let Q : Law α := trees.map fun G =>
      (splitProduct (posteriorSplit p (callWeight panel test observed s f) I) G, G)
    let likelihood := callLikelihood panel test observed s f
    let mass := avg P likelihood
    0 < mass ∧ mass = absentLikelihood panel observed f * I L ∧
      Q = P.map (fun t => (t.1 * likelihood t.2 / mass, t.2)) ∧
      (∀ t ∈ Q, 0 ≤ t.1) ∧ (Q.map Prod.fst).sum = 1 := by
  exact ReconciliationUncertainty.noisy_evidence panel test observed s f sensitivity falsePositive p I trees L valid leafValue pos priorNonneg priorNorm postNorm

theorem singleton_evidence {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (x : α) :
    0 < callLikelihood panel test observed s f (leaf x) ∧
      callLikelihood panel test observed s f (leaf x) =
        absentLikelihood panel observed f * callWeight panel test observed s f {x} := by
  exact ReconciliationUncertainty.singleton_evidence panel test observed s f sensitivity falsePositive x

theorem table_law {α : Type} [DecidableEq α] (R : Finset α → Prop)
    (rows : Finset α → Finset (Finset α × Finset α))
    (p : Finset α → Finset α → ℝ)
    (ne : ∀ C, R C → C.Nonempty)
    (parts : ∀ C, R C → 1 < C.card → ∀ e ∈ rows C,
      R e.1 ∧ R e.2 ∧ e.1 ⊂ C ∧ e.2 ⊂ C ∧ Disjoint e.1 e.2 ∧ e.1 ∪ e.2 = C)
    (nn : ∀ C, R C → 1 < C.card → ∀ e ∈ rows C, 0 ≤ p e.1 e.2)
    (norm : ∀ C, R C → 1 < C.card → (∑ e ∈ rows C, p e.1 e.2) = 1)
    (C : Finset α) (h : R C) (k : ℕ) (enough : C.card ≤ k) :
    let trees := expandTable rows k C
    (∀ G ∈ trees, (leaves G).Nodup ∧ support G = C ∧
      0 ≤ splitProduct p G ∧ ∀ U ∈ clades G, R U) ∧
    (trees.map (splitProduct p)).sum = 1 := by
  exact ReconciliationUncertainty.table_law R rows p ne parts nn norm C h k enough

theorem table_posterior {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (R : Finset α → Prop)
    (rows : Finset α → Finset (Finset α × Finset α))
    (p : Finset α → Finset α → ℝ)
    (ne : ∀ C, R C → C.Nonempty)
    (parts : ∀ C, R C → 1 < C.card → ∀ e ∈ rows C,
      R e.1 ∧ R e.2 ∧ e.1 ⊂ C ∧ e.2 ⊂ C ∧ Disjoint e.1 e.2 ∧ e.1 ∪ e.2 = C)
    (nn : ∀ C, R C → 1 < C.card → ∀ e ∈ rows C, 0 ≤ p e.1 e.2)
    (norm : ∀ C, R C → 1 < C.card → (∑ e ∈ rows C, p e.1 e.2) = 1)
    (I : Finset α → ℝ)
    (leafValue : ∀ x, I {x} = callWeight panel test observed s f {x})
    (inside : ∀ C, R C → 1 < C.card → I C =
      callWeight panel test observed s f C * ∑ e ∈ rows C, p e.1 e.2 * I e.1 * I e.2)
    (L : Finset α) (root : R L) :
    let trees := expandTable rows L.card L
    let q := posteriorSplit p (callWeight panel test observed s f) I
    let P : Law α := trees.map fun G => (splitProduct p G, G)
    let Q : Law α := trees.map fun G => (splitProduct q G, G)
    let likelihood := callLikelihood panel test observed s f
    let mass := avg P likelihood
    (∀ C, R C → 0 < I C) ∧ 0 < mass ∧ mass = absentLikelihood panel observed f * I L ∧
      Q = P.map (fun t => (t.1 * likelihood t.2 / mass, t.2)) ∧
      (∀ t ∈ Q, 0 ≤ t.1) ∧ (Q.map Prod.fst).sum = 1 := by
  exact ReconciliationUncertainty.table_posterior panel test observed s f sensitivity falsePositive R rows p ne parts nn norm I leafValue inside L root

theorem optimal_decision {α β : Type} [DecidableEq β] (P : Law α) (σ : α → β)
    (C : Finset β) (stem : Bool) (d l : ℝ) (allow : Finset β → Finset β → Prop)
    (hα : ∀ p ∈ P, (leaves p.2).Nodup)
    (cov : ∀ p ∈ P, support (project σ p.2) ⊆ C)
    (F : Finset β → ℝ) (base : ∀ x, F {x} = 0)
    (step : ∀ X Y, allow X Y → F (X ∪ Y) ≤ F X + F Y +
      splitWeight (P.map fun p => (p.1, project σ p.2)) stem d l X Y)
    (S : ReconciliationUncertainty.Tree β) (hs : admissible allow C S)
    (tight : ∀ p ∈ localSplits S, F (p.1 ∪ p.2) = F p.1 + F p.2 +
      splitWeight (P.map fun t => (t.1, project σ t.2)) stem d l p.1 p.2)
    (T : ReconciliationUncertainty.Tree β) (ht : admissible allow C T) :
    avg P (fun G => directCost S (project σ G) stem d l) ≤
      avg P (fun G => directCost T (project σ G) stem d l) := by
  exact ReconciliationUncertainty.optimal_decision P σ C stem d l allow hα cov F base step S hs tight T ht

theorem risk_of_reports {α β ι : Type} (P : Law α) (reports : Finset ι)
    (likelihood : ι → ReconciliationUncertainty.Tree α → ℝ) (mass : ι → ℝ)
    (positive : ∀ i ∈ reports, 0 < mass i)
    (loss : β → ReconciliationUncertainty.Tree α → ℝ) (choose rival : ι → β)
    (better : ∀ i ∈ reports,
      let Q := P.map fun p => (p.1 * likelihood i p.2 / mass i, p.2)
      avg Q (loss (choose i)) ≤ avg Q (loss (rival i))) :
    (∑ i ∈ reports, avg P (fun G => likelihood i G * loss (choose i) G)) ≤
      ∑ i ∈ reports, avg P (fun G => likelihood i G * loss (rival i) G) := by
  exact ReconciliationUncertainty.risk_of_reports P reports likelihood mass positive loss choose rival better

theorem split_error {α : Type} [DecidableEq α] (P Q : Law α) (stem : Bool) (d l : ℝ)
    (S : ReconciliationUncertainty.Tree α) (ε : ℝ)
    (bound : ∀ p ∈ localSplits S,
      |splitWeight P stem d l p.1 p.2 - splitWeight Q stem d l p.1 p.2| ≤ ε) :
    |(expectedCost P stem d l S - d * internalWithin P (support S)) -
      (expectedCost Q stem d l S - d * internalWithin Q (support S))| ≤
      ((localSplits S).length : ℝ) * ε := by
  exact ReconciliationUncertainty.split_error P Q stem d l S ε bound

theorem stability {ι : Type} (good : ι → Prop) (realCost estimated : ι → ℝ)
    (ε : ℝ) (bound : ∀ S, good S → |realCost S - estimated S| ≤ ε)
    (S : ι) (ok : good S)
    (best : ∀ T, good T → estimated S ≤ estimated T) (T : ι) (valid : good T) :
    realCost S ≤ realCost T + 2*ε ∧
      (estimated S + 2*ε < estimated T → realCost S < realCost T) := by
  exact ReconciliationUncertainty.stability good realCost estimated ε bound S ok best T valid

end ReconciliationUncertaintyChallenge
