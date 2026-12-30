module
public import FixedTaxonLikelihood.TargetDefs
public import FixedTaxonLikelihood.Compose
public import FixedTaxonLikelihood.Score
public import FixedTaxonLikelihood.Rank
public import FixedTaxonLikelihood.Winner
public import FixedTaxonLikelihood.Optimize
public import FixedTaxonLikelihood.Gates
public import FixedTaxonLikelihood.Example
public import FixedTaxonLikelihood.Uniform

@[expose] public noncomputable section

open FixedTaxonLikelihood Finset MvPolynomial

namespace FixedTaxonLikelihoodResult

/-- `lem:pack` Suppressing a path of length two multiplies its attenuations. -/
theorem channel_compose {r : ℕ} (hr : 2 ≤ r) (x y : ℝ) (i j : Fin r) :
    ∑ k : Fin r, ((1-x)/(r:ℝ) + if i = k then x else 0) *
      ((1-y)/(r:ℝ) + if k = j then y else 0) =
      (1-x*y)/(r:ℝ) + if i = j then x*y else 0 := by
  exact FixedTaxonLikelihoodProof.channel_compose hr x y i j

/-- `lem:pack` The least representatives classify exactly the equality patterns. -/
theorem equality_key {n r : ℕ} (s t : Fin n → Fin r) :
    patternKey s = patternKey t ↔ ∀ i j, s i = s j ↔ t i = t j := by
  exact FixedTaxonLikelihoodProof.equality_key s t

/-- `lem:pack` The grouped calculation agrees with full polynomial pruning. -/
theorem packed_site {d n r : ℕ} (T : Plan d n) (s : Fin n → Fin r) :
    site T s = packedSite r T (patternKey s) := by
  exact FixedTaxonLikelihoodProof.packed_site T s

/-- `lem:pack` Counts from each equality class may be pooled before exponentiation. -/
theorem packed_likelihood {d n r m : ℕ} (T : Plan d n) (data : Fin m → Fin n → Fin r)
    (c : Counts m) (x : Parameters d) :
    likelihood (fun i => site T (data i)) c x =
      ∏ k ∈ univ.image (fun i => patternKey (data i)),
        eval₂ (algebraMap ℚ ℝ) x (packedSite r T k) ^ tally data c k := by
  exact FixedTaxonLikelihoodProof.packed_likelihood T data c x

/-- `lem:pack` The pruning factors are nonnegative on the cube and positive off upper faces. -/
theorem site_bounds {d n r : ℕ} (hr : 2 ≤ r) (T : Plan d n) (s : Fin n → Fin r)
    (x : Parameters d) (hx : x ∈ cube d) :
    0 ≤ eval₂ (algebraMap ℚ ℝ) x (site T s) ∧
    ((∀ i, x i < 1) → 0 < eval₂ (algebraMap ℚ ℝ) x (site T s)) := by
  exact FixedTaxonLikelihoodProof.site_bounds hr T s x hx

/-- `lem:pack` The total degree is bounded by the number of edges in the pruning plan. -/
theorem site_degree {d n r : ℕ} (T : Plan d n) (s : Fin n → Fin r) :
    (site T s).totalDegree ≤ edges T := by
  exact FixedTaxonLikelihoodProof.site_degree T s

/-- `thm:threshold` Any completely observed site has probability at most one over the alphabet size. -/
theorem site_upper {d n r : ℕ} (hr : 2 ≤ r) (T : Plan d n) (s : Fin n → Fin r)
    (x : Parameters d) (hx : x ∈ cube d) :
    eval₂ (algebraMap ℚ ℝ) x (site T s) ≤ 1 / (r : ℝ) := by
  exact FixedTaxonLikelihoodProof.site_upper hr T s x hx

/-- `thm:threshold` A positive rational threshold bounds the total pattern multiplicity. -/
theorem threshold_length {d n r m : ℕ} (hr : 2 ≤ r) (T : Plan d n)
    (data : Fin m → Fin n → Fin r) (c : Counts m) (x : Parameters d) (hx : x ∈ cube d)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (attains : (a : ℝ) / b ≤ likelihood (fun i => site T (data i)) c x) :
    a * r ^ (∑ i, c i) ≤ b ∧ (∑ i, c i) ≤ Nat.log 2 b := by
  exact FixedTaxonLikelihoodProof.threshold_length hr T data c x hx a b ha hb attains

/-- `thm:threshold` After the length test, the packed product has polynomial degree. -/
theorem threshold_expansion {d n r m : ℕ} (T : Plan d n)
    (data : Fin m → Fin n → Fin r) (c : Counts m)
    (b : ℕ) (h : (∑ i, c i) ≤ Nat.log 2 b) :
    ∃ P : Poly d, P.totalDegree ≤ Nat.log 2 b * edges T ∧
      P = (∏ i, packedSite r T (patternKey (data i)) ^ c i) ∧
      ∀ x, eval₂ (algebraMap ℚ ℝ) x P = likelihood (fun i => site T (data i)) c x := by
  exact FixedTaxonLikelihoodProof.threshold_expansion T data c b h

/-- `lem:score` Cleared score in a single edge coordinate. -/
theorem cleared_log_derivative {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (i : Fin d) (positive : ∀ s, 0 < probability p x s) :
    HasDerivAt (fun t => logLikelihood p c (Function.update x i t))
      (cleared p c x i / (∏ s, probability p x s)) (x i) := by
  exact FixedTaxonLikelihoodProof.cleared_log_derivative p c x i positive

/-- `lem:score` The cleared score is polynomial, of degree independent of the data multiplicities. -/
theorem score_polynomial {d m : ℕ} (p : Factors d m) (c : Counts m)
    (i : Fin d) (D : ℕ) (hd : ∀ s, (p s).totalDegree ≤ D) :
    (∀ x, eval₂ (algebraMap ℚ ℝ) x (scorePoly p c i) = cleared p c x i) ∧
      (scorePoly p c i).totalDegree ≤ D * m - 1 := by
  exact FixedTaxonLikelihoodProof.score_polynomial p c i D hd

/-- `lem:score` Every cube maximizer has positive observed factors and a stationary face. -/
theorem cube_maximum_stationary {d m : ℕ} (p : Factors d m) (c : Counts m)
    (observed : ∀ s, 0 < c s)
    (nonnegative : ∀ x ∈ cube d, ∀ s, 0 ≤ probability p x s)
    (x₀ : Parameters d) (hx₀ : x₀ ∈ cube d)
    (positive : ∀ s, 0 < probability p x₀ s)
    (x : Parameters d) (hx : x ∈ cube d)
    (best : ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c x) :
    ∃ tag, x ∈ stationary p c tag := by
  exact FixedTaxonLikelihoodProof.cube_maximum_stationary p c observed nonnegative x₀ hx₀ positive x hx best

/-- `lem:score` The stationary score is constant along finite piecewise differentiable paths. -/
theorem stationary_constancy {d m : ℕ} (p : Factors d m) (c : Counts m)
    (tag : Fin d → Coord) (x y : Parameters d)
    (h : Relation.ReflTransGen (Arc (stationary p c tag)) x y) :
    likelihood p c x = likelihood p c y := by
  exact FixedTaxonLikelihoodProof.stationary_constancy p c tag x y h

/-- `lem:compare` Comparing factored products by a separated interval for the difference of logs. -/
theorem compare_interval {d m e n : ℕ} (p : Factors d m) (c : Counts m)
    (q : Factors e n) (k : Counts n)
    (x : Parameters d) (y : Parameters e)
    (hx : ∀ i, 0 < probability p x i) (hy : ∀ i, 0 < probability q y i)
    (l u gap : ℝ) (width : u-l < gap)
    (interval : logLikelihood p c x - logLikelihood q k y ∈ Set.Icc l u)
    (separation : logLikelihood p c x ≠ logLikelihood q k y →
      gap ≤ |logLikelihood p c x - logLikelihood q k y|) :
    (likelihood p c x < likelihood q k y ↔ u < 0) ∧
    (likelihood p c x = likelihood q k y ↔ l ≤ 0 ∧ 0 ≤ u) ∧
    (likelihood q k y < likelihood p c x ↔ 0 < l) := by
  exact FixedTaxonLikelihoodProof.compare_interval p c q k x y hx hy l u gap width interval separation

/-- `thm:fixed` Capturing stationary scores on each face decides finite attainment. -/
theorem samples_capture_finite_attainment {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (hx : x ∈ cube d)
    (best : ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c x)
    (samples : (Fin d → Coord) → Finset (Parameters d))
    (inStationary : ∀ tag y, y ∈ samples tag → y ∈ stationary p c tag)
    (maxStationary : ∀ y ∈ cube d, likelihood p c y = likelihood p c x →
      ∃ tag, y ∈ stationary p c tag)
    (sampleScores : ∀ tag y, y ∈ stationary p c tag →
      ∃ z ∈ samples tag, likelihood p c z = likelihood p c y) :
    (∃ y ∈ cube d, (∀ i, 0 < y i) ∧ likelihood p c y = likelihood p c x) ↔
      ∃ tag z, z ∈ samples tag ∧ (∀ i, tag i ≠ .lower) ∧
        likelihood p c z = likelihood p c x := by
  exact FixedTaxonLikelihoodProof.samples_capture_finite_attainment p c x hx best samples inStationary maxStationary sampleScores

/-- `thm:fixed` Every closed-cube value is approached from strictly interior parameters. -/
theorem interior_approximation {d m : ℕ} (p : Factors d m) (c : Counts m)
    (x : Parameters d) (hx : x ∈ cube d) (b : ℝ) (hb : b < likelihood p c x) :
    ∃ y ∈ interiorCube d, b < likelihood p c y := by
  exact FixedTaxonLikelihoodProof.interior_approximation p c x hx b hb

/-- `thm:fixed` A path representative on each stationary component suffices to find a global optimizer. -/
theorem samples_maximize {d m : ℕ} (p : Factors d m) (c : Counts m)
    (observed : ∀ s, 0 < c s)
    (nonnegative : ∀ x ∈ cube d, ∀ s, 0 ≤ probability p x s)
    (x₀ : Parameters d) (hx₀ : x₀ ∈ cube d)
    (positive : ∀ s, 0 < probability p x₀ s)
    (samples : (Fin d → Coord) → Finset (Parameters d))
    (hs : Sampled p c samples) :
    ∃ tag z, z ∈ samples tag ∧ z ∈ cube d ∧
      ∀ y ∈ cube d, likelihood p c y ≤ likelihood p c z := by
  exact FixedTaxonLikelihoodProof.samples_maximize p c observed nonnegative x₀ hx₀ positive samples hs

/-- `thm:fixed` Thresholds on the open cube require special care at equality. -/
theorem strict_threshold {d m : ℕ} (p : Factors d m) (c : Counts m)
    (observed : ∀ s, 0 < c s)
    (nonnegative : ∀ x ∈ cube d, ∀ s, 0 ≤ probability p x s)
    (x₀ : Parameters d) (hx₀ : x₀ ∈ cube d)
    (positive : ∀ s, 0 < probability p x₀ s)
    (samples : (Fin d → Coord) → Finset (Parameters d))
    (hs : Sampled p c samples) (b : ℝ) :
    (∃ y ∈ interiorCube d, b ≤ likelihood p c y) ↔
      ∃ tag z, z ∈ samples tag ∧
        (b < likelihood p c z ∨ (b = likelihood p c z ∧ ∀ i, tag i = .free)) := by
  exact FixedTaxonLikelihoodProof.strict_threshold p c observed nonnegative x₀ hx₀ positive samples hs b

/-- `thm:fixed` Separated log intervals identify cube winners and tied representatives. -/
theorem interval_winner {d m : ℕ} (p : Factors d m) (c : Counts m)
    (observed : ∀ s, 0 < c s)
    (nonnegative : ∀ x ∈ cube d, ∀ s, 0 ≤ probability p x s)
    (x₀ : Parameters d) (hx₀ : x₀ ∈ cube d) (positive : ∀ s, 0 < probability p x₀ s)
    (samples : (Fin d → Coord) → Finset (Parameters d)) (hs : Sampled p c samples)
    (tag : Fin d → Coord) (z : Parameters d) (hz : z ∈ samples tag)
    (l u gap : Parameters d → ℝ)
    (width : ∀ τ w, w ∈ samples τ → u w - l w < gap w)
    (interval : ∀ τ w, w ∈ samples τ →
      logLikelihood p c w - logLikelihood p c z ∈ Set.Icc (l w) (u w))
    (separation : ∀ τ w, w ∈ samples τ → logLikelihood p c w ≠ logLikelihood p c z →
      gap w ≤ |logLikelihood p c w - logLikelihood p c z|) :
    ((∀ y ∈ cube d, likelihood p c y ≤ likelihood p c z) ↔
      ∀ τ w, w ∈ samples τ → l w ≤ 0) ∧
    (∀ τ w, w ∈ samples τ → (likelihood p c w = likelihood p c z ↔ l w ≤ 0 ∧ 0 ≤ u w)) := by
  exact FixedTaxonLikelihoodProof.interval_winner p c observed nonnegative x₀ hx₀ positive samples hs tag z hz l u gap width interval separation

/-- `thm:fixed` Global optimization and finite attainment for the pruning polynomials. -/
theorem pruned_optimization {d n r m : ℕ} (hr : 2 ≤ r) (T : Plan d n)
    (data : Fin m → Fin n → Fin r) (c : Counts m) (observed : ∀ s, 0 < c s)
    (samples : (Fin d → Coord) → Finset (Parameters d))
    (hs : Sampled (fun i => site T (data i)) c samples) :
    let p : Factors d m := fun i => site T (data i)
    ∃ tag z, z ∈ samples tag ∧ z ∈ cube d ∧
      (∀ y ∈ cube d, likelihood p c y ≤ likelihood p c z) ∧
      ((∃ y ∈ cube d, (∀ i, 0 < y i) ∧ likelihood p c y = likelihood p c z) ↔
        ∃ τ w, w ∈ samples τ ∧ (∀ i, τ i ≠ .lower) ∧ likelihood p c w = likelihood p c z) ∧
      ((∃ y ∈ interiorCube d, likelihood p c y = likelihood p c z) ↔
        ∃ τ w, w ∈ samples τ ∧ (∀ i, τ i = .free) ∧ likelihood p c w = likelihood p c z) := by
  exact FixedTaxonLikelihoodProof.pruned_optimization hr T data c observed samples hs

/-- `thm:gates` The quadratic gate constraints enforce exactly the compressed-data likelihood. -/
theorem gates_correct {n d r m : ℕ} (T : Plan d n) (data : Fin m → Fin n → Fin r)
    (c : Counts m) (x : Parameters d) (y : ℝ) :
    likelihoodGates T data c x y ↔ y = likelihood (fun i => site T (data i)) c x := by
  exact FixedTaxonLikelihoodProof.gates_correct T data c x y

/-- `thm:gates` Feasibility of the gate system for any chosen parameter domain. -/
theorem gate_threshold {n d r m : ℕ} (T : Plan d n) (data : Fin m → Fin n → Fin r)
    (c : Counts m) (domain : Set (Parameters d)) (B : ℝ) :
    (∃ x ∈ domain, B ≤ likelihood (fun i => site T (data i)) c x) ↔
      ∃ x ∈ domain, ∃ y, likelihoodGates T data c x y ∧ B ≤ y := by
  exact FixedTaxonLikelihoodProof.gate_threshold T data c domain B

/-- `prop:quartet` The labeled site probability on the face where all pendant transitions are identities. -/
theorem face_value (x : ℝ) (a b : Fin 4) :
    eval₂ (algebraMap ℚ ℝ) (quartetFace x) (site quartetPlan ![a,a,b,b]) =
      if a = b then (1+3*x)/16 else (1-x)/16 := by
  exact FixedTaxonLikelihoodProof.face_value x a b

/-- `prop:quartet` The true closed-face optimum is unique, including the zero-attenuation case. -/
theorem face_optimum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    bestEdge a b ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, y ≠ bestEdge a b → edgeScore a b y < edgeScore a b (bestEdge a b) := by
  exact FixedTaxonLikelihoodProof.face_optimum a b ha hb

/-- `prop:quartet` Uniform labeled patterns have no finite-length maximizer. -/
theorem uniform_optimum (x : Parameters 5) (hx : x ∈ cube 5) :
    allPatterns x ≤ allPatterns 0 ∧
    (allPatterns x = allPatterns 0 ↔ ∀ s, quartetProb x s = 1/256) ∧
    ((∀ i, 0 < x i) → allPatterns x < allPatterns 0) := by
  exact FixedTaxonLikelihoodProof.uniform_optimum x hx

end FixedTaxonLikelihoodResult
