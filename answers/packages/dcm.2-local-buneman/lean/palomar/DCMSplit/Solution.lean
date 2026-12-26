module

public import DCMSplit.Defs

noncomputable section

@[expose] public section

open scoped BigOperators

namespace DCMSplitChallenge

open DCMSplit

variable {V W X : Type*} [Fintype V] [Fintype W] [Fintype X]
  [DecidableEq V] [DecidableEq W] [LinearOrder X]

/-- Lemma 1, the expanded local witnesses force all the retained splits. -/
theorem witnesses_define_refinement (S : Reference V X) (F : PairScheme V X)
    (hF : spanningPairs S F) (U : Reference W X)
    (hU : ∀ u v q, witnessAt S F u v q → displays (referenceSplits U) q) :
    referenceSplits S ⊆ referenceSplits U := by
  sorry

/-- Lemma 2, witness connectivity survives deletion of any two labels. -/
theorem witness_three_connectivity (S : Reference V X) (F : PairScheme V X)
    (hF : spanningPairs S F)
    (he : ∃ u v, S.adj u v = true ∧ inward S u ∧ inward S v)
    (removed : Finset X) (hremoved : removed.card ≤ 2)
    (a b : X) (ha : a ∉ removed) (hb : b ∉ removed) :
    Relation.ReflTransGen
      (fun x y => x ∉ removed ∧ y ∉ removed ∧ witnessGraph S F x y) a b := by
  sorry

/-- Lemma 2, connectivity within a single incident direction. -/
theorem direction_connected (S : Reference V X) (F : PairScheme V X)
    (hF : spanningPairs S F) (u v : V) (hu : inward S u) (he : S.adj u v = true)
    (a b : X) (ha : inDirection S u v a) (hb : inDirection S u v b) :
    Relation.ReflTransGen
      (fun x y => inDirection S u v x ∧ inDirection S u v y ∧ witnessGraph S F x y) a b := by
  sorry

/-- Lemma 2, when occupied gates differ, the closed-edge region is connected. -/
theorem closed_path_connected (S : Reference V X) (F : PairScheme V X)
    (hF : spanningPairs S F) (Z : Finset X) (hZ : 3 ≤ Z.card)
    (u v : V) (he : spanEdgePath S Z u v)
    (htwo : ∃ a b : X, ∃ w z : V, a ∉ Z ∧ b ∉ Z ∧ w ≠ z ∧
      w ∈ S.path u v ∧ z ∈ S.path u v ∧ spanVertex S Z w ∧ spanVertex S Z z ∧
      (∀ g, spanVertex S Z g → w ∈ S.path (S.tip a) g) ∧
      (∀ g, spanVertex S Z g → z ∈ S.path (S.tip b) g))
    (a b : X) (ha : onGatePath S Z u v a) (hb : onGatePath S Z u v b) :
    Relation.ReflTransGen
      (fun x y => onGatePath S Z u v x ∧ onGatePath S Z u v y ∧ witnessGraph S F x y) a b := by
  sorry

/-- Theorem 3, conservative SCA preserves compatible coarse splits. -/
theorem merge_retains_reference (S : Reference V X) (F : PairScheme V X)
    (hF : spanningPairs S F)
    (he : ∃ u v, S.adj u v = true ∧ inward S u ∧ inward S v)
    (G : X → X → Prop) (hcover : graphIncluded (witnessGraph S F) G)
    (order : List X) (horder : perfectOrder G order) (hall : ∀ x, x ∈ order)
    (charts : X → Splits X)
    (hcharts : ∀ x, validSystem (clique G order x) (charts x) ∧
       restrictSplits (referenceSplits S) (clique G order x) ⊆ charts x)
    (out : Splits X) (run : SCARun G order charts order out) :
    referenceSplits S ⊆ out := by
  sorry

/-- A fixed triangulated threshold graph, with errors controlled on its used pairs. -/
theorem local_buneman_retains (S : Reference V X) (T : Reference W X)
    (F : PairScheme V X) (hF : spanningPairs S F)
    (he : ∃ u v, S.adj u v = true ∧ inward S u ∧ inward S v)
    (D : X → X → ℝ) (epsilon : ℝ) (hε : 0 ≤ epsilon)
    (hD : ∀ a b, D a b = D b a) (hret : retainsLong S T epsilon)
    (G : X → X → Prop) (hcover : graphIncluded (witnessGraph S F) G)
    (hnear : ∀ a b, G a b → |D a b - distance T a b| ≤ epsilon)
    (order : List X) (horder : perfectOrder G order) (hall : ∀ x, x ∈ order)
    (cover : X → Finset X)
    (hchoice : ∀ x, clique G order x ⊆ cover x ∧ maximalClique G (cover x))
    (out : Splits X) (run : SCARun G order (bunemanCharts G order D cover) order out) :
    referenceSplits S ⊆ out := by
  sorry

/-- Theorem 4, concrete threshold window for retaining the contracted tree. -/
theorem threshold_window (S : Reference V X) (T : Reference W X)
    (F : PairScheme V X) (hF : spanningPairs S F)
    (he : ∃ u v, S.adj u v = true ∧ inward S u ∧ inward S v)
    (D : X → X → ℝ) (epsilon q Q Width : ℝ) (hε : 0 ≤ epsilon)
    (hD : ∀ a b, D a b = D b a) (hret : retainsLong S T epsilon)
    (hnear : nearError (distance T) D Q epsilon)
    (hwidth : ∀ a b, witnessGraph S F a b → distance T a b ≤ Width)
    (hwindow : Width + epsilon ≤ q ∧ q ≤ Q - 2 * epsilon)
    (G : X → X → Prop) (hfill : minimumFill D q G)
    (order : List X) (horder : perfectOrder G order) (hall : ∀ x, x ∈ order)
    (cover : X → Finset X)
    (hchoice : ∀ x, clique G order x ⊆ cover x ∧ maximalClique G (cover x))
    (out : Splits X) (run : SCARun G order (bunemanCharts G order D cover) order out) :
    referenceSplits S ⊆ out := by
  sorry

/-- The heterogeneous four-point margin in Corollary 5. -/
theorem heterogeneous_witness_margin (trueD estimated : X → X → ℝ)
    (q : Quartet X) (ell : ℝ) (hgap : 2 * ell ≤ margin trueD q)
    (herror :
      let δ := fun a b => |estimated a b - trueD a b|
      δ q.a q.b + δ q.c q.d +
        max (δ q.a q.c + δ q.b q.d) (δ q.a q.d + δ q.b q.c) < 2 * ell) :
    0 < margin estimated q := by
  sorry

/-- Corollary 5, binary candidates with protected witness margins retain the reference. -/
theorem binary_witnesses_suffice (S : Reference V X) (F : PairScheme V X)
    (hF : spanningPairs S F)
    (D : X → X → ℝ) (hD : ∀ a b, D a b = D b a)
    (G : X → X → Prop) (hcover : graphIncluded (witnessGraph S F) G)
    (order : List X) (horder : perfectOrder G order) (hall : ∀ x, x ∈ order)
    (cover : X → Finset X)
    (hchoice : ∀ x, clique G order x ⊆ cover x ∧ maximalClique G (cover x))
    (out : Splits X) (run : SCARun G order (bunemanCharts G order D cover) order out)
    (hphylo : validSystem Finset.univ out) (hn : 4 ≤ Fintype.card X)
    (hbinary : out.ncard = 2 * (2 * Fintype.card X - 3))
    (hmargin : ∀ u v q, witnessAt S F u v q → 0 < margin D q) :
    referenceSplits S ⊆ out := by
  sorry

/-- The deterministic inversion of the empirical mismatch error in the JC rate. -/
theorem jc_log_margin (d pHat Q epsilon : ℝ) (hd : 0 ≤ d) (hQ : 0 ≤ Q)
    (hε : 0 < epsilon)
    (hnear : Real.exp (-4 * Q / 3) ≤
      max (Real.exp (-4 * d / 3)) (1 - 4 * pHat / 3))
    (hdev : |pHat - (3 / 4) * (1 - Real.exp (-4 * d / 3))| ≤
      jcMismatchMargin Q epsilon) :
    0 < 1 - 4 * pHat / 3 ∧
      |(-3 / 4) * Real.log (1 - 4 * pHat / 3) - d| ≤ epsilon := by
  sorry

/-- Theorem 6, a fixed true tree admits a certified candidate but loses every split
at the threshold selected by greatest resolution and then greatest cutoff. -/
theorem phase_ii_obstruction (eps : ℝ) (heps : 0 < eps ∧ eps < 1 / 8) :
    (∃ T : Reference (Fin 8) FiveTaxon,
      distance T = fiveTrue ∧
      cherries (referenceSplits T) =
        ({({0, 2} : Finset FiveTaxon), {3, 4}} : Set (Finset FiveTaxon)) ∧
      (∀ u v, T.adj u v = true → inward T u → inward T v →
        2 * eps < T.length u v)) ∧
    (∀ x y z, fiveObserved eps x z ≤ fiveObserved eps x y + fiveObserved eps y z) ∧
    nearError fiveTrue (fiveObserved eps) 13 eps ∧
    fiveObserved eps 0 1 - fiveTrue 0 1 = eps ∧
    49 / 4 + eps ≤ 13 - 2 * eps ∧
    (∃ out, thresholdCandidate (fiveObserved eps) (49 / 4 + eps) out ∧
      cherries out = Set.singleton ({3, 4} : Finset FiveTaxon)) ∧
    (∃ q out, fiveSelected (fiveObserved eps) q out) ∧
    (∀ q out, fiveSelected (fiveObserved eps) q out →
      q = 22 ∧ cherries out = Set.singleton ({0, 1} : Finset FiveTaxon)) := by
  sorry

/-- Corollary 7, a rational pattern law realizes the desired pair correlation moments. -/
theorem rational_pair_moments (r : FiveTaxon × FiveTaxon → ℚ)
    (hpos : ∀ ij ∈ taxonPairs, 0 < r ij)
    (hsum : (∑ ij ∈ taxonPairs, r ij) < 1) :
    (∀ x, 0 < pairMass r x) ∧
    (∑ x : StatePattern, pairMass r x) = 1 ∧
    ∀ ij ∈ taxonPairs, (∑ x : StatePattern, pairMass r x * pairSignal x ij) = 3 * r ij := by
  sorry

end DCMSplitChallenge
