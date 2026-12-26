module
public import RelativeBlocks.Streaming
public import RelativeBlocks.Fair
public import RelativeBlocks.Quartet

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksResult

/-- `lem:edge` Mean signed contribution of one parent symbol. -/
theorem edge_spin (e : Branch) (x inserts : ℝ) :
    e.p * ((1 + e.θ) / 2 * x + (1 - e.θ) / 2 * (-x)) +
      inserts * (1 / 2 * 1 + 1 / 2 * (-1)) = transmission e * x := by
  exact RelativeBlocksProof.edge_spin e x inserts

/-- `lem:edge` Sum of the signed contributions across a parent word. -/
theorem word_spin (e : Branch) (s : Word) (ins : Bool → ℝ) :
    (s.map fun b =>
      let x : ℝ := if b then 1 else -1
      e.p * ((1 + e.θ) / 2 * x + (1 - e.θ) / 2 * (-x)) +
        ins b * (1 / 2 * 1 + 1 / 2 * (-1))).sum = transmission e * spinTotal s := by
  exact RelativeBlocksProof.word_spin e s ins

/-- `lem:edge` Along a path the conditional signed means multiply. -/
theorem ancestral_spin (E : Branch → Operator) (h : edgeLaw E) (es : List Branch) (s : Word) :
    ancestral E es spinTotal s = signal es * spinTotal s := by
  exact RelativeBlocksProof.ancestral_spin E h es s

/-- `lem:edge` Along a path the expected length factors multiply. -/
theorem ancestral_length (E : Branch → Operator) (h : edgeLaw E) (es : List Branch) (s : Word) :
    ancestral E es expectedSize s = growth es * expectedSize s := by
  exact RelativeBlocksProof.ancestral_length E h es s

/-- `lem:path` Cross moment from the two conditional means at a fork. -/
theorem fork_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Branch → Operator) (h : edgeLaw E) (left right : List Branch) (word : Ω → Word)
    (A B : Ω → ℝ) (m : ℝ) (hm : (∫ ω, (spinTotal (word ω)) ^ 2 ∂μ) = m)
    (hcross : (∫ ω, A ω * B ω ∂μ) =
      ∫ ω, ancestral E left spinTotal (word ω) * ancestral E right spinTotal (word ω) ∂μ) :
    (∫ ω, A ω * B ω ∂μ) = m * signal left * signal right := by
  exact RelativeBlocksProof.fork_moment μ E h left right word A B m hm hcross

/-- `lem:path` Strict attenuation gives a positive branch length. -/
theorem edge_length_pos (e : Branch) : 0 < -Real.log (attenuation e) := by
  exact RelativeBlocksProof.edge_length_pos e

/-- `lem:path` Normalizing the cross moment gives the exponential of minus the path length. -/
theorem normalized_path (m : ℝ) (hm : 0 < m) (left right : List Branch) :
    m * signal left * signal right / Real.sqrt ((m * growth left) * (m * growth right)) =
      Real.exp (-pathLength (left ++ right)) := by
  exact RelativeBlocksProof.normalized_path m hm left right

/-- `lem:path` Exact moments of a prefix of independent fair signs. -/
theorem sign_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (h : fairSigns μ Y) (n : ℕ) :
    MemLp (fun w => ∑ i ∈ range n, Y i w) 4 μ ∧
      (∫ w, (∑ i ∈ range n, Y i w) ∂μ) = 0 ∧
      (∫ w, (∑ i ∈ range n, Y i w) ^ 2 ∂μ) = n ∧
      (∫ w, (∑ i ∈ range n, Y i w) ^ 4 ∂μ) = 3*(n:ℝ)^2-2*n := by
  exact RelativeBlocksProof.sign_moments h n

/-- `lem:path` Conditional fair signs give history orthogonality and fairness at the first length. -/
theorem fair_history {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hp : ∀ w, P 0 w = 0 ∧ Monotone (fun i => P i w))
    (hm : ∀ k, Measurable (history P k))
    (hf : ∀ k a, μ {w | history P k w = a} ≠ 0 →
      fairSigns μ[|{w | history P k w = a}] Y) :
    signModel μ P Y ∧ fairAtLength μ P Y := by
  exact RelativeBlocksProof.fair_history hp hm hf

/-- `lem:path` Averaging the fair-sign moments over random family lengths. -/
theorem random_family_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} {a : ℝ}
    (hp : signModel μ P Y) (hx : lengthLaw μ P a) (hf : fairAtLength μ P Y) :
    MemLp (family P Y 0) 4 μ ∧ (∫ w, family P Y 0 w ∂μ) = 0 ∧
      (∫ w, family P Y 0 w ^ 2 ∂μ) = a ∧
      (∫ w, family P Y 0 w ^ 4 ∂μ) = ∫ w, 3*increment P 0 w^2 - 2*increment P 0 w ∂μ := by
  exact RelativeBlocksProof.random_family_moments hp hx hf

/-- `lem:path` Independent family pairs with conditionally fair signs require only their cross moment. -/
theorem pair_law_of_fair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : ℕ → Ω → ℕ} {Y Z : ℕ → Ω → ℝ} {a d c : ℝ}
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P a) (hy : lengthLaw μ Q d)
    (hf : fairAtLength μ P Y) (hg : fairAtLength μ Q Z)
    (hi : independentCopies μ (fun i w => (family P Y i w, family Q Z i w)))
    (hc : (∫ w, family P Y 0 w * family Q Z 0 w ∂μ) = c) :
    pairLaw μ (family P Y) (family Q Z) a d c := by
  exact RelativeBlocksProof.pair_law_of_fair hp hq hx hy hf hg hi hc

/-- `lem:drift` Maximal bound for centered prefix sums. -/
theorem prefix_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (meas : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (int : ∀ i, Integrable (X i) μ)
    (sq : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (center : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (v : ℝ) (variance : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ v)
    (n : ℕ) (r : ℝ) (hr : 0 < r) :
    μ.real {ω | ¬∀ i ≤ n, |partialLength X i ω| ≤ r} ≤ n*v/r^2 := by
  exact RelativeBlocksProof.prefix_bound X meas hi int sq center v variance n r hr

/-- `lem:drift` Uniform control of the prefixes at the chosen radius. -/
theorem length_drift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → Ω → ℕ) (m : ℝ)
    (X : ℕ → Ω → ℝ) (meas : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (int : ∀ i, Integrable (X i) μ)
    (sq : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (center : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (v : ℝ) (variance : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ v)
    (lengths : ∀ i ω, (P i ω : ℝ) - m*i = partialLength X i ω) :
    ∀ᶠ p in highProb μ, ∀ i ≤ p.1, |(P i p.2 : ℝ) - m*i| ≤ driftRadius p.1 := by
  exact RelativeBlocksProof.length_drift P m X meas hi int sq center v variance lengths

/-- `lem:bins` Unknown scale within fixed multiplicative bounds gives a finite grid. -/
theorem grid_membership {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℓ : ℕ → Ω → ℕ) (m : ℝ) (hm : 0 < m)
    (hl : Tendsto (fun p : ℕ × Ω => (ℓ p.1 p.2 : ℝ) / p.1) (highProb μ) (𝓝 m)) :
    ∃ d, ∀ᶠ p in highProb μ, binsFor (ℓ p.1 p.2) ∈ gridSet d p.1 := by
  exact RelativeBlocksProof.grid_membership ℓ m hm hl

/-- `lem:bins` The candidate bin counts grow uniformly while bin-boundary errors vanish. -/
theorem grid_rates (d : ℕ) (m : ℝ) :
    (∀ k, (gridSet d k).card ≤ 2*d+1) ∧
    Tendsto (fun k => gridPower (Nat.log 2 k - d)) atTop atTop ∧
    (∀ᶠ k in atTop, ∀ b ∈ gridSet d k,
      gridPower (Nat.log 2 k - d) ≤ b ∧ (b:ℝ) ≤ gridUpper d k) ∧
    Tendsto (fun k : ℕ => driftRadius k / k) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => gridUpper d k * (2*driftRadius k + m + 1) / k) atTop (𝓝 0) := by
  exact RelativeBlocksProof.grid_rates d m

/-- `lem:bins` The running minimum bin count is the count at the minimum length. -/
theorem streaming_bins (m n : ℕ) :
    binsFor (min m n) = min (binsFor m) (binsFor n) ∧
    ∃ d : ℕ, binsFor m = 2^d * binsFor (min m n) := by
  exact RelativeBlocksProof.streaming_bins m n

/-- `lem:bins` Quotient and remainder give the proportional endpoint. -/
theorem streaming_cut (n b j : ℕ) (hb : 0 < b) :
    cut n b j = (n / b)*j + (n % b)*j/b := by
  exact RelativeBlocksProof.streaming_cut n b j hb

/-- `lem:bins` Adding consecutive fine bins gives the exact coarse sum for any word length. -/
theorem streaming_halving (n b j : ℕ) (Y : ℕ → ℝ) :
    (∑ t ∈ bin n (2*b) (2*j), Y t) + (∑ t ∈ bin n (2*b) (2*j+1), Y t) =
      ∑ t ∈ bin n b j, Y t := by
  exact RelativeBlocksProof.streaming_halving n b j Y

/-- `lem:endpoint` A common prefix drift bound controls all proportional endpoints. -/
theorem cut_drift (k b j : ℕ) (hb : 0 < b) (hj : j ≤ b) (P : ℕ → ℕ)
    (m R : ℝ) (hm : 0 ≤ m) (h : ∀ i ≤ k, |(P i:ℝ) - m*i| ≤ R) :
    |(cut (P k) b j:ℝ) - P (cut k b j)| ≤ 2*R + m + 1 := by
  exact RelativeBlocksProof.cut_drift k b j hb hj P m R hm h

/-- `lem:endpoint` Prefix drift gives the observed length per family. -/
theorem length_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ℕ → Ω → ℕ) (m : ℝ) (R : ℕ → ℝ)
    (hr : Tendsto (fun k : ℕ => R k / (k:ℝ)) atTop (𝓝 0))
    (hd : ∀ᶠ p in highProb μ, ∀ i ≤ p.1, |(P i p.2:ℝ) - m*i| ≤ R p.1) :
    Tendsto (fun p : ℕ × Ω => (P p.1 p.2:ℝ) / p.1) (highProb μ) (𝓝 m) := by
  exact RelativeBlocksProof.length_limit P m R hr hd

/-- `lem:endpoint` The minimum observed length per family tends to the minimum growth factor. -/
theorem minimum_length {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Type*} [Fintype I] [Nonempty I] (P : I → ℕ → Ω → ℕ) (Y : I → ℕ → Ω → ℝ)
    (a : I → ℝ) (hp : ∀ i, signModel μ (P i) (Y i)) (hx : ∀ i, lengthLaw μ (P i) (a i)) :
    Tendsto (fun p : ℕ × Ω => (minLeaf P p.1 p.2:ℝ) / p.1)
      (highProb μ) (𝓝 (univ.inf' univ_nonempty a)) := by
  exact RelativeBlocksProof.minimum_length P Y a hp hx

/-- `lem:ideal` Mean and variance of ideal squared sums at a deterministic bin count. -/
theorem ideal_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F) (k b : ℕ) (hb : 0 < b) :
    (∫ w, ideal X k b w ∂μ) = k*v ∧
      Var[ideal X k b; μ] ≤ (F+3*v^2) * (k*((k:ℝ)/b + 1)) := by
  exact RelativeBlocksProof.ideal_moments h k b hb

/-- `lem:ideal` A deviation bound for the ideal energy per family. -/
theorem ideal_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F)
    (k b : ℕ) (hk : 0 < k) (hb : 0 < b) (ε : ℝ) (he : 0 < ε) :
    μ.real {w | ε ≤ |ideal X k b w / k - v|} ≤
      (F+3*v^2) / ε^2 * (1/(b:ℝ) + 1/(k:ℝ)) := by
  exact RelativeBlocksProof.ideal_tail h k b hk hb ε he

/-- `lem:ideal` Convergence of ideal energies for data-dependent bin counts in bounded candidate sets. -/
theorem adaptive_ideal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F)
    (B : ℕ → Ω → ℕ) (C : ℕ → Finset ℕ) (L : ℕ → ℕ) (M : ℕ)
    (hM : ∀ᶠ k in atTop, (C k).card ≤ M)
    (hB : ∀ᶠ p in highProb μ, B p.1 p.2 ∈ C p.1)
    (hL : Tendsto L atTop atTop)
    (hl : ∀ᶠ k in atTop, ∀ b ∈ C k, L k ≤ b) :
    Tendsto (fun p : ℕ × Ω => ideal X p.1 (B p.1 p.2) p.2 / p.1) (highProb μ) (𝓝 v) := by
  exact RelativeBlocksProof.adaptive_ideal h B C L M hM hB hL hl

/-- `lem:signs` With endpoint displacement at most D the expected squared error is at most 2bD. -/
theorem discrepancy_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Y : ℕ → Ω → ℝ} (h : orthogonal ν Y) (R : ℕ → ℕ) (k b : ℕ) (D : ℝ)
    (hd : closeCuts k b R D) :
    Integrable (fun w => energy b (mismatch R k b Y w)) ν ∧
      (∫ w, energy b (mismatch R k b Y w) ∂ν) ≤ (2*b*D) * ν.real Set.univ := by
  exact RelativeBlocksProof.discrepancy_bound h R k b D hd

/-- `lem:signs` Markov bound after averaging over the observed length histories. -/
theorem discrepancy_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} (h : signModel μ P Y)
    (k b : ℕ) (hb : 0 < b) (D t : ℝ) (hD : 0 ≤ D) (ht : 0 < t) :
    μ.real {w | closeCuts k b (fun i => P i w) D ∧ t ≤ discrepancy P Y k b w} ≤
      2*b*D / t := by
  exact RelativeBlocksProof.discrepancy_tail h k b hb D t hD ht

/-- `thm:convergence` Endpoint errors vanish in mean square per ancestral family, in probability. -/
theorem selected_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} (h : signModel μ P Y)
    (m : ℝ) (hm : 0 < m) (B : ℕ → Ω → ℕ) (d : ℕ)
    (hB : ∀ᶠ p in highProb μ, B p.1 p.2 ∈ gridSet d p.1)
    (hd : ∀ᶠ p in highProb μ, ∀ i ≤ p.1, |(P i p.2:ℝ) - m*i| ≤ driftRadius p.1) :
    Tendsto (fun p : ℕ × Ω => discrepancy P Y p.1 (B p.1 p.2) p.2 / p.1)
      (highProb μ) (𝓝 0) := by
  exact RelativeBlocksProof.selected_error h m hm B d hB hd

/-- `thm:convergence` Vanishing scaled residual energies preserve the limiting dot product. -/
theorem dot_transfer {α : Type*} {l : Filter α} {b k : α → ℕ}
    {x y u v : α → ℕ → ℝ} {a d c : ℝ}
    (hx : Tendsto (fun p => energy (b p) (x p) / k p) l (𝓝 a))
    (hy : Tendsto (fun p => energy (b p) (y p) / k p) l (𝓝 d))
    (hc : Tendsto (fun p => dotBins (b p) (x p) (y p) / k p) l (𝓝 c))
    (hu : Tendsto (fun p => energy (b p) (u p - x p) / k p) l (𝓝 0))
    (hv : Tendsto (fun p => energy (b p) (v p - y p) / k p) l (𝓝 0)) :
    Tendsto (fun p => dotBins (b p) (u p) (v p) / k p) l (𝓝 c) := by
  exact RelativeBlocksProof.dot_transfer hx hy hc hu hv

/-- `thm:convergence` Normalization by the empirical energies gives a cosine in the unit interval in absolute value. -/
theorem cosine_bound (b : ℕ) (x y : ℕ → ℝ) : |cosine b x y| ≤ 1 := by
  exact RelativeBlocksProof.cosine_bound b x y

/-- `thm:convergence` Consistency of both measured energies and the measured cross sum. -/
theorem measured_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (a d c : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P a) (hy : lengthLaw μ Q d)
    (h : pairLaw μ (family P Y) (family Q Z) a d c)
    (B : ℕ → Ω → ℕ) (g : ℕ) (hB : ∀ᶠ p in highProb μ, B p.1 p.2 ∈ gridSet g p.1) :
    Tendsto (fun p : ℕ × Ω =>
      energy (B p.1 p.2) (measured P Y p.1 (B p.1 p.2) p.2) / p.1) (highProb μ) (𝓝 a) ∧
    Tendsto (fun p : ℕ × Ω =>
      energy (B p.1 p.2) (measured Q Z p.1 (B p.1 p.2) p.2) / p.1) (highProb μ) (𝓝 d) ∧
    Tendsto (fun p : ℕ × Ω =>
      dotBins (B p.1 p.2) (measured P Y p.1 (B p.1 p.2) p.2)
        (measured Q Z p.1 (B p.1 p.2) p.2) / p.1) (highProb μ) (𝓝 c) := by
  exact RelativeBlocksProof.measured_limits P Q Y Z a d c ha hd hp hq hx hy h B g hB

/-- `thm:convergence` Consistency of the cosine using the observed bin count. -/
theorem cosine_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (a d c : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P a) (hy : lengthLaw μ Q d)
    (h : pairLaw μ (family P Y) (family Q Z) a d c)
    (ℓ : ℕ → Ω → ℕ) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hl : Tendsto (fun p : ℕ × Ω => (ℓ p.1 p.2 : ℝ) / p.1) (highProb μ) (𝓝 m₀)) :
    Tendsto (fun p : ℕ × Ω => estimate ℓ P Q Y Z p.1 p.2) (highProb μ) (𝓝 (c / Real.sqrt (a*d))) := by
  exact RelativeBlocksProof.cosine_limit P Q Y Z a d c ha hd hp hq hx hy h ℓ m₀ hm₀ hl

/-- `thm:convergence` Clipping and the logarithm preserve consistency at a positive correlation. -/
theorem distance_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (a d c : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P a) (hy : lengthLaw μ Q d)
    (h : pairLaw μ (family P Y) (family Q Z) a d c)
    (ℓ : ℕ → Ω → ℕ) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hl : Tendsto (fun p : ℕ × Ω => (ℓ p.1 p.2 : ℝ) / p.1) (highProb μ) (𝓝 m₀))
    (hc : 0 < c / Real.sqrt (a*d)) (hc' : c / Real.sqrt (a*d) ≤ 1) :
    TendstoInMeasure μ (inferred ℓ P Q Y Z) atTop (fun _ => -Real.log (c / Real.sqrt (a*d))) := by
  exact RelativeBlocksProof.distance_limit P Q Y Z a d c ha hd hp hq hx hy h ℓ m₀ hm₀ hl hc hc'

/-- `thm:convergence` The limiting distance of a pair is the sum of its branch lengths. -/
theorem pair_path_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (m : ℝ) (hm : 0 < m)
    (left right : List Branch)
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P (m * growth left))
    (hy : lengthLaw μ Q (m * growth right))
    (h : pairLaw μ (family P Y) (family Q Z) (m * growth left) (m * growth right)
      (m * signal left * signal right))
    (ℓ : ℕ → Ω → ℕ) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hl : Tendsto (fun p : ℕ × Ω => (ℓ p.1 p.2 : ℝ) / p.1) (highProb μ) (𝓝 m₀)) :
    TendstoInMeasure μ (inferred ℓ P Q Y Z) atTop (fun _ => pathLength (left ++ right)) := by
  exact RelativeBlocksProof.pair_path_limit P Q Y Z m hm left right hp hq hx hy h ℓ m₀ hm₀ hl

/-- `thm:tree` A reconstruction map with a positive safety radius succeeds with probability tending to one. -/
theorem safety_recovery {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J τ : Type*} [Finite J] (D : J → ℝ) (E : J → ℕ → Ω → ℝ) (NJ : (J → ℝ) → τ)
    (truth : τ) (r : ℝ) (hr : 0 < r)
    (atteson : ∀ x : J → ℝ, (∀ j, |x j - D j| < r/2) → NJ x = truth)
    (lim : ∀ j, TendstoInMeasure μ (E j) atTop (fun _ => D j)) :
    Tendsto (fun k => μ.real {w | NJ (fun j => E j k w) ≠ truth}) atTop (𝓝 0) := by
  exact RelativeBlocksProof.safety_recovery D E NJ truth r hr atteson lim

/-- `thm:tree` Consistency from the family laws and a safety bound for the tree algorithm. -/
theorem tree_recovery {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I J τ : Type*} [Fintype I] [Nonempty I] [Finite J]
    (P : I → ℕ → Ω → ℕ) (Y : I → ℕ → Ω → ℝ) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, signModel μ (P i) (Y i)) (hx : ∀ i, lengthLaw μ (P i) (a i))
    (u v : J → I) (left right : J → List Branch) (m : J → ℝ) (hm : ∀ j, 0 < m j)
    (hu : ∀ j, a (u j) = m j * growth (left j))
    (hv : ∀ j, a (v j) = m j * growth (right j))
    (h : ∀ j, pairLaw μ (family (P (u j)) (Y (u j))) (family (P (v j)) (Y (v j)))
      (a (u j)) (a (v j)) (m j * signal (left j) * signal (right j)))
    (NJ : (J → ℝ) → τ) (truth : τ) (r : ℝ) (hr : 0 < r)
    (atteson : ∀ x : J → ℝ, (∀ j, |x j - pathLength (left j ++ right j)| < r/2) → NJ x = truth) :
    Tendsto (fun k => μ.real {w | NJ (fun j =>
      inferred (minLeaf P) (P (u j)) (P (v j)) (Y (u j)) (Y (v j)) k w) ≠ truth})
      atTop (𝓝 0) := by
  exact RelativeBlocksProof.tree_recovery P Y a ha hp hx u v left right m hm hu hv h NJ truth r hr atteson

/-- `thm:tree` Error below half the minimum edge length preserves every rooted triple. -/
theorem triples_radius {I E : Type*} (S : Finset E) (C : E → I → Bool) (w : E → ℝ)
    (o : I) (ht : Resolved S C o) (r : ℝ) (hr : 0 < r) (hw : ∀ e ∈ S, r ≤ w e)
    (d : I × I → ℝ) (hd : ∀ p, |d p - splitMetric S C w p| < r/2) :
    readTriples o d = rootedTriples S C o := by
  exact RelativeBlocksProof.triples_radius S C w o ht r hr hw d hd

/-- `thm:tree` The direct rooted-triple procedure recovers the split metric's topology in probability. -/
theorem triples_consistency {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I E : Type*} [Fintype I] [Nonempty I]
    (P : I → ℕ → Ω → ℕ) (Y : I → ℕ → Ω → ℝ) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, signModel μ (P i) (Y i)) (hx : ∀ i, lengthLaw μ (P i) (a i))
    (left right : I × I → List Branch) (m : I × I → ℝ) (hm : ∀ j, 0 < m j)
    (hu : ∀ j, a j.1 = m j * growth (left j))
    (hv : ∀ j, a j.2 = m j * growth (right j))
    (h : ∀ j, pairLaw μ (family (P j.1) (Y j.1)) (family (P j.2) (Y j.2))
      (a j.1) (a j.2) (m j * signal (left j) * signal (right j)))
    (S : Finset E) (C : E → I → Bool) (w : E → ℝ) (o : I) (ht : Resolved S C o)
    (r : ℝ) (hr : 0 < r) (hw : ∀ e ∈ S, r ≤ w e)
    (hd : ∀ j, pathLength (left j ++ right j) = splitMetric S C w j) :
    Tendsto (fun k => μ.real {w | readTriples o (fun j : I × I =>
      inferred (minLeaf P) (P j.1) (P j.2) (Y j.1) (Y j.2) k w) ≠ rootedTriples S C o})
      atTop (𝓝 0) := by
  exact RelativeBlocksProof.triples_consistency P Y a ha hp hx left right m hm hu hv h S C w o ht r hr hw hd

end RelativeBlocksResult
