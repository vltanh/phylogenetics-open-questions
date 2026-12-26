module
public import AlignmentMargins.Failure
public import AlignmentMargins.Distance

@[expose] public section

namespace AlignmentMarginsResult

open AlignmentMargins Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- `lem:block` The shift preserves row order and fixes the homology and column counts. -/
theorem shifted_pair_counts {X : Type*} [DecidableEq X] (m : ℕ) (focal i : X)
    (hne : i ≠ focal) (chosen : Finset (Fin m)) :
    validTable (shifted focal chosen) ∧
      (matching (shifted focal chosen) focal i).card = 2 * m - chosen.card ∧
      (matching (shifted focal chosen) focal i ∩ matching (gapless (2*m)) focal i).card =
        2 * m - 2 * chosen.card ∧
      tcCount (shifted focal chosen) = 2 * m - 2 * chosen.card ∧
      (∀ a b, a ≠ focal → b ≠ focal →
        matching (shifted focal chosen) a b = matching (gapless (2*m)) a b) := by
  exact AlignmentMarginsProof.shifted_pair_counts m focal i hne chosen

/-- `lem:block` Exact overlap for either orientation of a pair. -/
theorem shifted_size {X : Type*} [DecidableEq X] {m : ℕ} (z i j : X) (h : i ≠ j)
    (s : Finset (Fin m)) :
    (matching (shifted z s) i j).card = 2*m - (if i = z ∨ j = z then s.card else 0) ∧
    (matching (shifted z s) i j ∩ matching (gapless (2*m)) i j).card =
      2*m - (if i = z ∨ j = z then 2*s.card else 0) := by
  exact AlignmentMarginsProof.shifted_size z i j h s

/-- `lem:block` The score numerator and denominator after shifting any subset of blocks. -/
theorem shifted_sum {X : Type*} [DecidableEq X] {q m : ℕ}
    (rows : X → Fin (2*m) → Fin q) (z i j : X) (h : i ≠ j) (s : Finset (Fin m)) :
    pairedScore rows (shifted z s) i j =
      ((∑ k, score (rows i k) (rows j k)) + ∑ b ∈ s,
        (if i = z then
          (score (rows i (firstPos b)) (rows j (secondPos b)) -
           score (rows i (firstPos b)) (rows j (firstPos b)) -
           score (rows i (secondPos b)) (rows j (secondPos b)))
         else if j = z then
          (score (rows i (secondPos b)) (rows j (firstPos b)) -
           score (rows i (firstPos b)) (rows j (firstPos b)) -
           score (rows i (secondPos b)) (rows j (secondPos b)))
         else 0)) / ((2*m:ℕ) - (if i = z ∨ j = z then (s.card:ℝ) else 0)) := by
  exact AlignmentMarginsProof.shifted_sum rows z i j h s

/-- `lem:block` The signed change against a repeated state. -/
theorem block_direction (q : ℕ) (hq : 2 ≤ q) (A B : Fin q) (hne : A ≠ B)
    (flag : Bool) :
    let repeated := if flag then A else B
    score A repeated - (score A repeated + score B repeated) = blockChange q flag := by
  exact AlignmentMarginsProof.block_direction q hq A B hne flag

/-- `thm:failure` The finite equal-input pattern law has total mass one. -/
theorem model_mass {n q : ℕ} (hq : 2 ≤ q) (M : Model n) :
    ∑ x : Fin n → Fin q, siteMass M x = 1 := by
  exact AlignmentMarginsProof.model_mass hq M

/-- `thm:failure` All pattern masses are nonnegative. -/
theorem model_nonneg {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (x : Fin n → Fin q) :
    0 ≤ siteMass M x := by
  exact AlignmentMarginsProof.model_nonneg hq M x

/-- `thm:failure` A uniform positive lower bound when all branch correlations are at most one half. -/
theorem model_lower {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (h : ∀ v, M.theta v ≤ 1/2)
    (x : Fin n → Fin q) : 1/(q:ℝ) * (1/(2*q:ℝ))^M.k ≤ siteMass M x := by
  exact AlignmentMarginsProof.model_lower hq M h x

/-- `thm:failure` The expected signed score equals the product of the separating edge correlations. -/
theorem pair_moment {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (i j : Fin n) :
    ∑ x : Fin n → Fin q, siteMass M x * score (x i) (x j) = corr M i j := by
  exact AlignmentMarginsProof.pair_moment hq M i j

/-- `thm:failure` Almost sure regularity of site means and disjoint block frequencies. -/
theorem iid_reference_regular {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n q : ℕ} (hq : 2 ≤ q) (M : Model n)
    (stream : ℕ → Ω → Fin n → Fin q)
    (hobs : ∀ k x, MeasurableSet {ω | stream k ω = x})
    (hiid : ∀ (m : ℕ) (data : Fin m → Fin n → Fin q),
      μ {ω | ∀ i : Fin m, stream i.val ω = data i} =
        ENNReal.ofReal (∏ i : Fin m, siteMass M (data i))) :
    ∀ᵐ ω ∂μ, regular M (fun k => stream k ω) := by
  exact AlignmentMarginsProof.iid_reference_regular μ hq M stream hobs hiid

/-- `thm:failure` A prescribed direction as a mixture of block types. -/
theorem box_mixture (q n : ℕ) (hq : 2 ≤ q) (target : Fin n → ℝ)
    (bounds : ∀ i, -1 ≤ target i ∧ target i ≤ 1 / (q - 1 : ℝ)) :
    ∃ weights : (Fin n → Bool) → ℝ,
      (∀ sigma, 0 ≤ weights sigma) ∧ (∑ sigma, weights sigma) = 1 ∧
      ∀ i, (∑ sigma, weights sigma * blockChange q (sigma i)) = target i := by
  exact AlignmentMarginsProof.box_mixture q n hq target bounds

/-- `thm:failure` Equal homology counts with disjoint limiting tree topologies. -/
theorem equal_scores_disjoint_limits (n q : ℕ) (hn : 4 ≤ n) (hq : 2 ≤ q)
    (alpha : ℝ) (ha : 0 < alpha) :
    ∃ M M' : Model n, (∀ A, internalSplit M A → ¬ internalSplit M' A) ∧
      ∃ alg₁ alg₂ : (m : ℕ) → (Fin n → Fin (2*m) → Fin q) → Table (Fin n) (2*m),
        ∀ stream : ℕ → Fin n → Fin q, regular M stream →
          (∀ᶠ m : ℕ in atTop,
            let rows := toRows stream (2*m)
            let A := alg₁ m rows
            let B := alg₂ m rows
            validTable A ∧ validTable B ∧ scoresEqual A B ∧
            1 - alpha < (tcCount A : ℝ) / (2*m : ℕ) ∧
            1 - alpha <
              (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else
                (matching A i j ∩ matching (gapless (2*m)) i j).card) /
              ((n * (n - 1) * (2*m) : ℕ) : ℝ)) ∧
          ∀ i j : Fin n, i ≠ j →
            Tendsto (fun m => pairedScore (toRows stream (2*m))
              (alg₁ m (toRows stream (2*m))) i j) atTop (nhds (corr M i j)) ∧
            Tendsto (fun m => pairedScore (toRows stream (2*m))
              (alg₂ m (toRows stream (2*m))) i j) atTop (nhds (corr M' i j)) := by
  exact AlignmentMarginsProof.equal_scores_disjoint_limits n q hn hq alpha ha

/-- `thm:failure` The pairwise score is the affine transform of mismatch frequency. -/
theorem score_correction {X : Type*} {q L : ℕ} (hq : 2 ≤ q)
    (symbols : X → Fin L → Fin q) (A : Table X L) (i j : X)
    (h : (matching A i j).Nonempty) :
    pairedScore symbols A i j = 1 - (q:ℝ)/(q-1:ℝ) *
      mismatchMean (matching A i j) (fun p => decide (symbols i p.1 ≠ symbols j p.2)) := by
  exact AlignmentMarginsProof.score_correction hq symbols A i j h

/-- `thm:failure` Convergence of the corrected distances. -/
theorem corrected_convergence {n : ℕ} (M : Model n) (i j : Fin n) (g : ℕ → ℝ)
    (hg : Tendsto g atTop (nhds (corr M i j))) :
    (∀ᶠ m in atTop, 0 < g m) ∧
      Tendsto (fun m => -Real.log (g m)) atTop (nhds (modelDistance M i j)) := by
  exact AlignmentMarginsProof.corrected_convergence M i j g hg

/-- `prop:short` An explicit range of short internal edges giving a strict reversal. -/
theorem short_edge_interval (q : ℕ) (hq : 2 ≤ q) (s mu u : ℝ) (hs : 0 < s)
    (hmu : 0 < mu) (hsmall : mu < s ^ 2 / 2)
    (hu : s^2 - mu/4 ≤ s^2 * u) :
    0 < u ∧
      s ^ 4 * (u ^ 2 - 1) + mu * s ^ 2 * (1 + u / (q - 1 : ℝ)) > 0 ∧
      0 < s ^ 2 * u - mu := by
  exact AlignmentMarginsProof.short_edge_interval q hq s mu u hs hmu hsmall hu

/-- `prop:short` Existence of a short edge with the required margin. -/
theorem short_edge_reversal (q : ℕ) (hq : 2 ≤ q) (s mu : ℝ) (hs : 0 < s)
    (hs' : s < 1) (hmu : 0 < mu) (hsmall : mu < s ^ 2 / 2) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      s ^ 4 * (u ^ 2 - 1) + mu * s ^ 2 * (1 + u / (q - 1 : ℝ)) > 0 ∧
      0 < s ^ 2 * u - mu := by
  exact AlignmentMarginsProof.short_edge_reversal q hq s mu hs hs' hmu hsmall

/-- `lem:projection` The overlap bound for two nonempty finite matchings. -/
theorem mismatch_projection_bound (L : ℕ)
    (A H : Finset (Fin L × Fin L)) (hA : A.Nonempty) (hH : H.Nonempty)
    (different : Fin L × Fin L → Bool) :
    |mismatchMean A different - mismatchMean H different| ≤ projectionError A H := by
  exact AlignmentMarginsProof.mismatch_projection_bound L A H hA hH different

/-- `lem:projection` A Boolean event on the pair space attaining the bound for a larger first matching. -/
theorem mismatch_exact {L : ℕ} (A H : Finset (Fin L × Fin L)) (hA : A.Nonempty)
    (hle : H.card ≤ A.card) :
    |mismatchMean A (fun p => decide (p ∉ H)) -
      mismatchMean H (fun p => decide (p ∉ H))| = projectionError A H := by
  exact AlignmentMarginsProof.mismatch_exact A H hA hle

/-- `lem:projection` The directly observed reference interval lies inside the transferred interval. -/
theorem benchmark_containment (a h e t : ℝ) (he : |a-h| ≤ e) :
    Set.Icc (h-t) (h+t) ⊆ Set.Icc (a-e-t) (a+e+t) := by
  exact AlignmentMarginsProof.benchmark_containment a h e t he

/-- `thm:predict` Expected mismatch for a pair in the equal-input model. -/
theorem mismatch_moment {n q : ℕ} (hq : 2 ≤ q) (M : Model n) (i j : Fin n) :
    ∑ x : Fin n → Fin q, siteMass M x * (if x i ≠ x j then 1 else 0) =
      ((q - 1 : ℝ) / q) * (1 - corr M i j) := by
  exact AlignmentMarginsProof.mismatch_moment hq M i j

/-- `thm:predict` The sampling event for a fixed mask with pair-specific sample sizes. -/
theorem mask_noise {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype I] {N : ℕ} (hN : 0 < N) (hI : Fintype.card I ≤ N) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ < 1) (p : I → ℝ) (L : I → ℕ) (hL : ∀ i, 0 < L i)
    (X : (i : I) → Fin (L i) → Ω → ℝ)
    (hi : ∀ i, iIndepFun (X i) μ) (hmeas : ∀ i k, AEMeasurable (X i k) μ)
    (hb : ∀ i k, ∀ᵐ ω ∂μ, X i k ω ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i k, (∫ z, X i k z ∂μ) = p i) :
    μ.real {ω | ∃ i, Real.sqrt (Real.log (((2*N:ℕ):ℝ)/δ) / (2*L i)) <
      |(∑ k, X i k ω) / L i - p i|} ≤ δ := by
  exact AlignmentMarginsProof.mask_noise hN hI hd hd' p L hL X hi hmeas hb hp

/-- `thm:predict` Simultaneous finite-sample coverage for a gapless reference. -/
theorem simultaneous_reference_hoeffding (n q L : ℕ) (hn : 4 ≤ n) (hq : 2 ≤ q)
    (hL : 0 < L) (M : Model n) (delta : ℝ) (hdelta : 0 < delta) (hdelta' : delta < 1) :
    1 - delta ≤
      ∑ data : Fin L → Fin n → Fin q,
        (if ∀ i j : Fin n, i ≠ j →
          |((Finset.univ.filter fun k : Fin L => data k i ≠ data k j).card : ℝ) / L -
            ((q - 1 : ℝ) / q) * (1 - corr M i j)|
            ≤ Real.sqrt (Real.log (((2 * (n.choose 2) : ℕ) : ℝ) / delta) / (2 * L))
        then ∏ k : Fin L, siteMass M (data k) else 0) := by
  exact AlignmentMarginsProof.simultaneous_reference_hoeffding n q L hn hq hL M delta hdelta hdelta'

/-- `thm:predict` Transfer the reference event to every estimate with the given pair bound. -/
theorem simultaneous_transfer {X : Type*} (reference empirical truth error sampling : X → X → ℝ)
    (href : ∀ i j, |reference i j - truth i j| ≤ sampling i j)
    (halign : ∀ i j, |empirical i j - reference i j| ≤ error i j) :
    ∀ i j, |empirical i j - truth i j| ≤ error i j + sampling i j := by
  exact AlignmentMarginsProof.simultaneous_transfer reference empirical truth error sampling href halign

/-- `thm:predict` A simultaneous correlation interval for arbitrary estimated matchings. -/
theorem matching_interval {n q m : ℕ} (hq : 2 ≤ q) (M : Model n) (i j : Fin n)
    (H : Finset (Fin m × Fin m)) (hH : H.Nonempty)
    (d : Fin m × Fin m → Bool) (t : ℝ)
    (hr : |mismatchMean H d - ((q-1:ℝ)/q)*(1-corr M i j)| ≤ t) :
    ∀ A : Finset (Fin m × Fin m), A.Nonempty →
      let a := mismatchMean A d
      let r := projectionError A H + t
      max 0 (1-(q:ℝ)/(q-1:ℝ)*(a+r)) ≤ corr M i j ∧
        corr M i j ≤ min 1 (1-(q:ℝ)/(q-1:ℝ)*(a-r)) := by
  exact AlignmentMarginsProof.matching_interval hq M i j H hH d t hr

/-- `thm:predict` Strict four-point comparison with both cross pairings. -/
theorem quartet_certificate {X : Type*} (truth low high : X → X → ℝ)
    (hbound : ∀ i j, low i j ≤ truth i j ∧ truth i j ≤ high i j)
    (a b c d : X) (hcert : quartetCert low high a b c d) :
    quartetCert truth truth a b c d := by
  exact AlignmentMarginsProof.quartet_certificate truth low high hbound a b c d hcert

/-- `thm:predict` A strict comparison with one rival forces a separating edge. -/
theorem split_quartet_witness {n : ℕ} (M : Model n) (a b c d : Fin n)
    (low high : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, low i j ≤ modelDistance M i j ∧ modelDistance M i j ≤ high i j)
    (h : high a b + high c d < max (low a c + low b d) (low a d + low b c)) :
    ∃ v : Fin M.k, (a ∈ splitSide M v ∧ b ∈ splitSide M v ∧
      c ∉ splitSide M v ∧ d ∉ splitSide M v) ∨
      (c ∈ splitSide M v ∧ d ∈ splitSide M v ∧
      a ∉ splitSide M v ∧ b ∉ splitSide M v) := by
  exact AlignmentMarginsProof.split_quartet_witness M a b c d low high hbound h

/-- `thm:predict` Crossing witnesses can depend on cuts of the two proposed sides. -/
theorem split_cut_certificate {n : ℕ} (M : Model n) (A : Finset (Fin n))
    (ha : 2 ≤ A.card) (hb : A.card + 2 ≤ n)
    (low high : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, low i j ≤ modelDistance M i j ∧ modelDistance M i j ≤ high i j)
    (hcuts : ∀ U V : Finset (Fin n), U.Nonempty → U ⊂ A → V.Nonempty → V ⊂ Aᶜ →
      ∃ a b c d, a ∈ U ∧ b ∈ A \ U ∧ c ∈ V ∧ d ∈ Aᶜ \ V ∧
        high a b + high c d < max (low a c + low b d) (low a d + low b c)) :
    internalSplit M A := by
  exact AlignmentMarginsProof.split_cut_certificate M A ha hb low high hbound hcuts

/-- `thm:predict` The split certificate in products of correlation bounds. -/
theorem cut_product {n : ℕ} (M : Model n) (A : Finset (Fin n))
    (ha : 2 ≤ A.card) (hb : A.card + 2 ≤ n)
    (L U : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, 0 ≤ L i j ∧ L i j ≤ corr M i j ∧ corr M i j ≤ U i j)
    (hcuts : ∀ X Y : Finset (Fin n), X.Nonempty → X ⊂ A → Y.Nonempty → Y ⊂ Aᶜ →
      ∃ a b c d, a ∈ X ∧ b ∈ A \ X ∧ c ∈ Y ∧ d ∈ Aᶜ \ Y ∧
        min (U a c * U b d) (U a d * U b c) < L a b * L c d) :
    internalSplit M A := by
  exact AlignmentMarginsProof.cut_product M A ha hb L U hbound hcuts

/-- `thm:predict` All Cartesian combinations of spanning pair sets certify the split. -/
theorem split_certificate {n : ℕ} (M : Model n) (A : Finset (Fin n))
    (ha : 2 ≤ A.card) (hb : A.card + 2 ≤ n)
    (P Q : Fin n → Fin n → Prop)
    (hp : spans (↑A : Set (Fin n)) P) (hq : spans ((↑A : Set (Fin n))ᶜ) Q)
    (low high : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, low i j ≤ modelDistance M i j ∧ modelDistance M i j ≤ high i j)
    (hcert : ∀ a b c d, P a b → Q c d → quartetCert low high a b c d) :
    internalSplit M A := by
  exact AlignmentMarginsProof.split_certificate M A ha hb P Q hp hq low high hbound hcert

/-- `thm:predict` The certified split count bounds normalized false negatives. -/
theorem recall_from_certified {A : Type*} [DecidableEq A]
    (truth report certified : Finset A) (htrue : 0 < truth.card)
    (h1 : certified ⊆ truth) (h2 : certified ⊆ report) :
    ((truth \ report).card : ℝ) / truth.card ≤
      1 - (certified.card : ℝ) / truth.card := by
  exact AlignmentMarginsProof.recall_from_certified truth report certified htrue h1 h2

end AlignmentMarginsResult
