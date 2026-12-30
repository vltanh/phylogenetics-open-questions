module

public import TransversalSTAR

@[expose] public section

open scoped BigOperators
open TransversalSTAR
noncomputable section
namespace TransversalSTARChallenge

set_option linter.unusedSectionVars false

section

theorem literal_pruning_depth {σ α : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
    (T : TransversalSTAR.Tree α) (u : σ → α) (i j : σ) :
    TransversalSTAR.Tree.optionDepth (u i) (u j) (T.retain (selected u)) = prunedDepth u i j T := by
  exact TransversalSTAR.depth_after_literal_pruning T u i j

end

section

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]

theorem prunedDepth_eq_eventDepth (T : TransversalSTAR.Tree α) (hT : T.Valid)
    (u : σ → α) (i j : σ) : prunedDepth u i j T = eventDepth u i j T := by
  exact TransversalSTAR.prunedDepth_eq_eventDepth T hT u i j

theorem oriented_mean (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (L R : Finset α) (i j : σ) (hij : i ≠ j) :
    (∑ u : σ → α, jointWeight q u * orientedScore L R u i j) =
      localMean q L R i j := by
  exact TransversalSTAR.oriented_mean q hq L R i j hij

end

section

theorem occupancy_formula {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
    (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : TransversalSTAR.Tree α) (hT : T.Valid) (i j : σ) (hij : i ≠ j) :
    projectedDepth q T i j = fastDepth q i j T := by
  exact TransversalSTAR.projection_formula q hq T hT i j hij

theorem literal_star_average {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
    (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : TransversalSTAR.Tree α) (i j : σ) (hij : i ≠ j) :
    projectedSTAR q T i j = ∑ u : σ → α, jointWeight q u *
      (2 * ((Fintype.card σ : ℝ) -
        TransversalSTAR.Tree.optionDepth (u i) (u j) (T.retain (selected u)))) := by
  exact TransversalSTAR.star_literal_average q hq T i j hij

end

section

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]

theorem star_formula (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (T : TransversalSTAR.Tree α) (hT : T.Valid) (i j : σ) (hij : i ≠ j) :
    projectedSTAR q T i j = 2 * ((Fintype.card σ : ℝ) - fastDepth q i j T) := by
  exact TransversalSTAR.star_formula q hq T hT i j hij

theorem uniformChoice_normalized (samples : σ → Finset α)
    (hs : ∀ s, (samples s).Nonempty) (s : σ) :
    (∑ a, uniformChoice samples s a) = 1 := by
  exact TransversalSTAR.uniformChoice_normalized samples hs s

end

section

theorem uniform_region_count {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α]
    (samples : σ → Finset α) (s : σ) (C : Finset α) :
    regionMass (uniformChoice samples) s C =
      ((samples s ∩ C).card : ℝ) / (samples s).card := by
  exact TransversalSTAR.uniformChoice_region samples s C

theorem pruned_range {σ α : Type*} [Fintype σ] [DecidableEq α]
    (u : σ → α) (i j : σ) (hne : u i ≠ u j) (T : TransversalSTAR.Tree α) (hv : T.Valid)
    (hi : u i ∈ T.leaves) (hj : u j ∈ T.leaves) :
    0 ≤ prunedDepth u i j T ∧
    prunedDepth u i j T + 2 ≤ ((T.leaves ∩ selected u).card : ℝ) := by
  exact TransversalSTAR.pruned_range u i j hne T hv hi hj

theorem star_range {σ α : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (hn : ∀ s a, 0 ≤ q s a) (T : TransversalSTAR.Tree α) (hv : T.Valid) (i j : σ) (hij : i ≠ j)
    (hs : ∀ u, jointWeight q u ≠ 0 → u i ≠ u j ∧ u i ∈ T.leaves ∧ u j ∈ T.leaves) :
    4 ≤ projectedSTAR q T i j ∧ projectedSTAR q T i j ≤ 2 * Fintype.card σ := by
  exact TransversalSTAR.star_range q hq hn T hv i j hij hs

theorem skip_pair_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (x : σ → ℝ) (i j : σ) (hij : i ≠ j) :
    skipPair x i j = ∏ s, if s = i ∨ s = j then 1 else x s := by
  exact TransversalSTAR.skip_pair_eq x i j hij

theorem fast_avoid {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : σ → ℝ) (i j : σ) (hij : i ≠ j) :
    skipPair (fun s => 1 - p s) i j = avoidOthers p i j := by
  exact TransversalSTAR.fast_avoid p i j hij

theorem restriction_expectation {Ω U τ : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (q : Ω → U → ℝ)
    (r : Ω → U → τ) (f : τ → ℝ) :
    (∑ ω, p ω * conditionalMean q (fun ω u => f (r ω u)) ω) =
      ∑ t, pushforward p q r t * f t := by
  exact TransversalSTAR.pushforward_expectation p q r f

end

section

variable {Ω U τ J : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    [Fintype J]

theorem mean_from_common_restriction_law (p : Ω → ℝ) (q : Ω → U → ℝ)
    (r : Ω → U → τ) (P : τ → ℝ) (hP : pushforward p q r = P) (f : τ → ℝ) :
    (∑ ω, p ω * conditionalMean q (fun ω u => f (r ω u)) ω) = ∑ t, P t * f t := by
  exact TransversalSTAR.mean_from_common_restriction_law p q r P hP f

end

section

theorem fixed_restrictions {Ω U τ : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (q : U → ℝ) (r : Ω → U → τ) (P : τ → ℝ)
    (hq : ∑ u, q u = 1)
    (hfixed : ∀ u, q u ≠ 0 → ∀ t, (∑ ω, p ω * ind (r ω u = t)) = P t) :
    pushforward p (fun _ => q) r = P := by
  exact TransversalSTAR.fixed_restrictions p q r P hq hfixed

theorem star_mean {σ α Ω τ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype Ω] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (T : Ω → TransversalSTAR.Tree α) (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (r : Ω → (σ → α) → τ) (P : τ → ℝ) (d : τ → ℝ)
    (i j : σ) (hij : i ≠ j)
    (hfixed : ∀ u, jointWeight q u ≠ 0 → ∀ t, (∑ ω, p ω * ind (r ω u = t)) = P t)
    (hd : ∀ ω u, jointWeight q u ≠ 0 → d (r ω u) =
      2 * ((Fintype.card σ : ℝ) -
        TransversalSTAR.Tree.optionDepth (u i) (u j) ((T ω).retain (selected u)))) :
    (∑ ω, p ω * projectedSTAR q (T ω) i j) = ∑ t, P t * d t := by
  exact TransversalSTAR.star_mean p T q hq r P d i j hij hfixed hd

end

section

variable {Ω U τ J : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    [Fintype J]

theorem weighted_common_mean (w : J → ℝ) (a : J → ℝ) (μ : ℝ)
    (hw : ∑ j, w j = 1) (ha : ∀ j, a j = μ) :
    (∑ j, w j * a j) = μ := by
  exact TransversalSTAR.weighted_common_mean w a μ hw ha

end

section

theorem weight_mean {J Ω : Type*} [Fintype J] [Fintype Ω]
    (p : Ω → ℝ) (X : J → Ω → ℝ) (w : J → ℝ) (μ : ℝ)
    (hw : ∑ j, w j = 1) (hx : ∀ j, ∑ ω, p ω * X j ω = μ) :
    ∑ ω, p ω * weightEstimate w X ω = μ := by
  exact TransversalSTAR.weight_mean p X w μ hw hx

theorem product_restrictions {J Ω U τ : Type*} [Fintype J] [DecidableEq J]
    [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : J → Ω → ℝ) (q : J → Ω → U → ℝ) (r : J → Ω → U → τ) (P : J → τ → ℝ)
    (h : ∀ j, pushforward (p j) (q j) (r j) = P j) :
    pushforward (jointWeight p)
      (fun g => jointWeight (fun j => q j (g j)))
      (fun g u j => r j (g j) (u j)) = jointWeight P := by
  exact TransversalSTAR.product_restrictions p q r P h

theorem output_law {J Ω U τ : Type*} [Fintype J] [DecidableEq J]
    [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : J → Ω → ℝ) (q : J → Ω → U → ℝ) (r : J → Ω → U → τ) (P : J → τ → ℝ)
    (h : ∀ j, pushforward (p j) (q j) (r j) = P j) (f : (J → τ) → ℝ) :
    (∑ g : J → Ω, jointWeight p g * ∑ u : J → U,
      jointWeight (fun j => q j (g j)) u * f (fun j => r j (g j) (u j))) =
      ∑ t, jointWeight P t * f t := by
  exact TransversalSTAR.output_law p q r P h f

theorem conditional_variance_identity {Ω U : Type*} [Fintype Ω] [Fintype U]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    sampledRisk p q f μ = projectedRisk p q f μ + residualRisk p q f := by
  exact TransversalSTAR.risk_decomposition p q f hq μ

end

section

variable {Ω U K : Type*} [Fintype Ω] [Fintype U] [Fintype K]

theorem risk_domination (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq0 : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    projectedRisk p q f μ ≤ sampledRisk p q f μ := by
  exact TransversalSTAR.risk_domination p q f hp hq0 hq μ

end

section

theorem all_contrasts_improve {Ω U K : Type*} [Fintype Ω] [Fintype U] [Fintype K]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (X : Ω → U → K → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq0 : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (c : K → ℝ) (μ : ℝ) :
    (∑ ω, p ω * ((∑ k, c k * conditionalMean q (fun ω u => X ω u k) ω) - μ)^2)
      ≤ sampledRisk p q (contrast c X) μ := by
  exact TransversalSTAR.contrast_domination p q X hp hq0 hq c μ

theorem risk_strict_iff {Ω U : Type*} [Fintype Ω] [Fintype U]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (f : Ω → U → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hn : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (μ : ℝ) :
    projectedRisk p q f μ < sampledRisk p q f μ ↔
    ∃ ω u, 0 < p ω ∧ 0 < q ω u ∧ f ω u ≠ conditionalMean q f ω := by
  exact TransversalSTAR.risk_strict_iff p q f hp hn hq μ

theorem variance_saving {Ω U τ : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    (p : Ω → ℝ) (q : Ω → U → ℝ) (r : Ω → U → τ) (P : τ → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hn : ∀ ω u, 0 ≤ q ω u)
    (hq : ∀ ω, ∑ u, q ω u = 1) (h : pushforward p q r = P)
    (f : τ → ℝ) (μ : ℝ) :
    let F := fun ω u => f (r ω u)
    let V := meanSquare P f μ
    let R := residualRisk p q F
    0 ≤ R ∧ R ≤ V ∧ meanSquare p (conditionalMean q F) μ = V - R := by
  exact TransversalSTAR.variance_saving p q r P hp hn hq h f μ

theorem weight_risk {J Ω : Type*} [Fintype J] [Fintype Ω]
    (p : Ω → ℝ) (X : J → Ω → ℝ) (w : J → ℝ) (μ V : ℝ) (R : J → ℝ)
    (hw : ∑ j, w j = 1)
    (hm : ∀ i j, i ≠ j → (∑ ω, p ω * ((X i ω - μ) * (X j ω - μ))) = 0)
    (hv : ∀ j, meanSquare p (X j) μ = V - R j) :
    meanSquare p (weightEstimate w X) μ = weightRisk w V R := by
  exact TransversalSTAR.weight_risk p X w μ V R hw hm hv

theorem equal_normalized (J : Type*) [Fintype J] [Nonempty J] :
    (∑ _j : J, equalShare J) = 1 := by
  exact TransversalSTAR.equal_normalized J

theorem weight_squares {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (hw : ∑ j, w j = 1) :
    (∑ j, w j ^ 2) = equalShare J + ∑ j, (w j - equalShare J)^2 := by
  exact TransversalSTAR.weight_squares w hw

theorem weight_identity {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (R : J → ℝ) (hw : ∑ j, w j = 1) :
    weightRisk w V R = equalShare J * V + (∑ j, (w j - equalShare J)^2) * V -
      ∑ j, w j ^ 2 * R j := by
  exact TransversalSTAR.weight_identity w V R hw

theorem robust_risk {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (hw : ∑ j, w j = 1) (hV : 0 < V) :
    (∀ R : J → ℝ, (∀ j, 0 ≤ R j ∧ R j ≤ V) → weightRisk w V R ≤ equalShare J * V) ↔
      ∀ j, w j = equalShare J := by
  exact TransversalSTAR.robust_risk w V hw hV

theorem robust_among_designs {J A : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (R : A → J → ℝ) (hw : ∑ j, w j = 1) (hV : 0 < V)
    (hr : ∀ a j, 0 ≤ R a j ∧ R a j ≤ V)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ a, ∀ j, R a j ≤ ε) :
    (∀ a, weightRisk w V (R a) ≤ equalShare J * V) ↔
      ∀ j, w j = equalShare J := by
  exact TransversalSTAR.robust_among_designs w V R hw hV hr hsmall

theorem no_downweight {J : Type*} [Fintype J] [Nonempty J]
    (w : J → ℝ) (V : ℝ) (R : J → ℝ) (hw : ∑ j, w j = 1) (hV : 0 < V)
    (hR : ∀ j, 0 ≤ R j) (hsmall : ∀ j, 0 < R j → |w j| ≤ equalShare J)
    (hne : ∃ j, w j ≠ equalShare J) :
    weightRisk (fun _ => equalShare J) V R < weightRisk w V R := by
  exact TransversalSTAR.no_downweight w V R hw hV hR hsmall hne

theorem oracle_weights (K V R : ℝ) (hK : 0 < K) (hV : 0 < V) (hr : 0 ≤ R) (hR : R ≤ V) :
    1/(K+1) ≤ oracleShare K V R ∧ oracleShare K V R ≤ 1 ∧
    ∀ w, oneRisk K V R w = oneRisk K V R (oracleShare K V R) +
      (((K+1)*V - K*R)/K) * (w - oracleShare K V R)^2 := by
  exact TransversalSTAR.oracle_weights K V R hK hV hr hR

theorem optimal_share (K V R : ℝ) (hK : 0 < K) (hV : 0 < V) (hr : 0 ≤ R) (hR : R ≤ V)
    (w : ℝ) :
    oneRisk K V R (oracleShare K V R) ≤ oneRisk K V R w ∧
    (oneRisk K V R (oracleShare K V R) = oneRisk K V R w ↔ w = oracleShare K V R) := by
  exact TransversalSTAR.optimal_share K V R hK hV hr hR w

end

section

variable {Ω U τ J : Type*} [Fintype Ω] [Fintype U] [Fintype τ] [DecidableEq τ]
    [Fintype J]

theorem triple_margin (a b ahat bhat ε gap : ℝ)
    (hg : a + gap ≤ b) (he : 2 * ε < gap)
    (ha : |ahat - a| ≤ ε) (hb : |bhat - b| ≤ ε) : ahat < bhat := by
  exact TransversalSTAR.triple_margin a b ahat bhat ε gap hg he ha hb

end

section

theorem contrast_error {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (Y : Ω → ℝ) (μ : ℝ)
    (hn : ∀ ω, 0 ≤ p ω) (hp : ∑ ω, p ω = 1)
    (hμ : 0 < μ) (hy : ∑ ω, p ω * Y ω = μ) :
    (∑ ω, p ω * ind (Y ω ≤ 0)) ≤ meanSquare p Y μ / (meanSquare p Y μ + μ^2) := by
  exact TransversalSTAR.contrast_error p Y μ hn hp hμ hy

theorem triple_error_bound {J Ω K : Type*} [Fintype J] [Fintype Ω] [Fintype K]
    (p : Ω → ℝ) (X : K → J → Ω → ℝ) (w : J → ℝ) (μ V : K → ℝ) (R : K → J → ℝ)
    (hn : ∀ ω, 0 ≤ p ω) (hp : ∑ ω, p ω = 1) (hw : ∑ j, w j = 1)
    (hμ : ∀ k, 0 < μ k) (hx : ∀ k j, ∑ ω, p ω * X k j ω = μ k)
    (hm : ∀ k i j, i ≠ j → (∑ ω, p ω * ((X k i ω - μ k) * (X k j ω - μ k))) = 0)
    (hv : ∀ k j, meanSquare p (X k j) (μ k) = V k - R k j) :
    (∑ ω, p ω * ind (∃ k, weightEstimate w (X k) ω ≤ 0)) ≤
      ∑ k, weightRisk w (V k) (R k) / (weightRisk w (V k) (R k) + μ k ^ 2) := by
  exact TransversalSTAR.triple_error_bound p X w μ V R hn hp hw hμ hx hm hv

theorem witness_valid : witness.Valid := by
  exact TransversalSTAR.witness_valid

theorem witness_pruning_false : witness.retain (selected (witnessChoice false)) =
    some (.fork (.fork (.leaf 0) (.leaf 2)) (.fork (.leaf 3) (.leaf 4))) := by
  exact TransversalSTAR.witness_pruning_false

theorem witness_pruning_true : witness.retain (selected (witnessChoice true)) =
    some (.fork (.fork (.leaf 2) (.leaf 1)) (.fork (.leaf 3) (.leaf 4))) := by
  exact TransversalSTAR.witness_pruning_true

theorem witness_values :
    witnessRaw 0 1 = 7 ∧ witnessRaw 2 3 = 8 ∧ witnessRaw 0 2 = 10 ∧
      witnessProjected 0 1 = 6 ∧ witnessProjected 2 3 = 6 ∧ witnessProjected 0 2 = 8 := by
  exact TransversalSTAR.witness_values

theorem no_scalar_correction :
    ¬∃ w c : ℝ, ∀ i j : Fin 4, i ≠ j → w * witnessRaw i j + c = witnessProjected i j := by
  exact TransversalSTAR.scalar_reweighting_impossible

theorem root_first_merger (k : ℕ) :
    (rootMoments (k+2)).1 =
      (2/(k+2 : ℝ))*((rootMoments (k+1)).1 + 1) +
      (1-2/(k+2 : ℝ))*(rootMoments (k+1)).1 ∧
    (rootMoments (k+2)).2 =
      (2/((k+2 : ℝ)*(k+1 : ℝ)))*(rootMoments (k+1)).1 +
      (1-2/((k+2 : ℝ)*(k+1 : ℝ)))*(rootMoments (k+1)).2 := by
  exact TransversalSTAR.root_first_merger k

theorem lineage_masses (x : ℝ) (hx : 0 < x) (hlt : x < 1) :
    let two := 3*(x-x^3)/2
    let one := 1-x^3-two
    0 < x^3 ∧ 0 < two ∧ 0 < one ∧ one + two + x^3 = 1 := by
  exact TransversalSTAR.lineage_masses x hx hlt

theorem single_pair_contrasts (x : ℝ) :
    oneDistance x ordinaryPair = oneDistance x otherPair ∧
    oneDistance x acrossPair - oneDistance x ordinaryPair = 2 * (1-x) * (x+3) / 3 := by
  exact TransversalSTAR.single_pair_contrasts x

theorem duplicated_pair_contrast (x u : ℝ) :
    fullDistance x u otherPair otherPair - fullDistance x u ordinaryPair extraPair =
      u * (1-x)^2 * (5*x^2 + 6*x + 12) / 18 := by
  exact TransversalSTAR.duplicated_pair_contrast x u

theorem mean_scalar_obstruction (x u : ℝ) (hx : 0 < x) (hlt : x < 1) (hu : 0 < u) :
    ¬∃ w c : ℝ,
      w * fullDistance x u ordinaryPair extraPair + c = oneDistance x ordinaryPair ∧
      w * fullDistance x u otherPair otherPair + c = oneDistance x otherPair ∧
      w * fullDistance x u acrossPair acrossPair + c = oneDistance x acrossPair := by
  exact TransversalSTAR.mean_scalar_obstruction x u hx hlt hu

theorem merger_bounds (k : ℕ) :
    (rootMoments (k+3)).1 ≥ (rootMoments (k+3)).2 ∧
    (rootMoments (k+3)).2 ≥ 1/3 := by
  exact TransversalSTAR.merger_bounds k

theorem time_factor (k : ℕ) :
    (∏ i ∈ Finset.range k,
      (((i : ℝ)+3)*((i : ℝ)+2))/(((i : ℝ)+4)*((i : ℝ)+1))) =
      3*((k : ℝ)+1)/((k : ℝ)+3) ∧ 3*((k : ℝ)+1)/((k : ℝ)+3) < 3 := by
  exact TransversalSTAR.time_factor k

theorem positive_depth_gap {J : Type*} [Fintype J] (p : J → ℝ) (k : J → ℕ)
    (failure bad : J → ℝ) (r x : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∃ j, 0 < p j)
    (hr : 2 ≤ r) (hx : 0 ≤ x) (hsmall : 4*(3*r+4)*x < 1)
    (hf : ∀ j, 0 ≤ failure j ∧ failure j ≤ 4*x)
    (hb : ∀ j, -(r+1) ≤ bad j) :
    0 < ∑ j, p j * ((1 - failure j) * (rootMoments (k j + 3)).2 + failure j * bad j) := by
  exact TransversalSTAR.positive_depth_gap p k failure bad r x hp hs hr hx hsmall hf hb

theorem mismatch_from_depth_gap (x r d e : ℝ) (hx : 0 < x) (hlt : x < 1)
    (hd : e < d) :
    ¬∃ w c z : ℝ, w * (2*(r+3-d)) + c = oneDistance x ordinaryPair ∧
      w * (2*(r+3-e)) + c = oneDistance x otherPair ∧
      w * z + c = oneDistance x acrossPair := by
  exact TransversalSTAR.mismatch_from_depth_gap x r d e hx hlt hd

end

end TransversalSTARChallenge
