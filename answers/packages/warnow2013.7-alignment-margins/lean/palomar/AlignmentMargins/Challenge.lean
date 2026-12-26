module

public import AlignmentMargins.Defs

@[expose] public section

namespace AlignmentMarginsChallenge

open AlignmentMargins Filter MeasureTheory
open scoped BigOperators

/-- Lemma 1, the shift retains all row orders and has fixed pair and column counts. -/
theorem shifted_pair_counts {X : Type*} [DecidableEq X] (m : ℕ) (focal i : X)
    (hne : i ≠ focal) (chosen : Finset (Fin m)) :
    validTable (shifted focal chosen) ∧
      (matching (shifted focal chosen) focal i).card = 2 * m - chosen.card ∧
      (matching (shifted focal chosen) focal i ∩ matching (gapless (2*m)) focal i).card =
        2 * m - 2 * chosen.card ∧
      tcCount (shifted focal chosen) = 2 * m - 2 * chosen.card ∧
      (∀ a b, a ≠ focal → b ≠ focal →
        matching (shifted focal chosen) a b = matching (gapless (2*m)) a b) := by
  sorry

/-- Lemma 1, the two outcomes can change the signed pair sums in opposite directions. -/
theorem block_direction (q : ℕ) (hq : 2 ≤ q) (A B : Fin q) (hne : A ≠ B)
    (flag : Bool) :
    let repeated := if flag then A else B
    score A repeated - (score A repeated + score B repeated) = blockChange q flag := by
  sorry

/-- Theorem 2, a prescribed direction can be obtained as a mixture of block types. -/
theorem box_mixture (q n : ℕ) (hq : 2 ≤ q) (target : Fin n → ℝ)
    (bounds : ∀ i, -1 ≤ target i ∧ target i ≤ 1 / (q - 1 : ℝ)) :
    ∃ weights : (Fin n → Bool) → ℝ,
      (∀ sigma, 0 ≤ weights sigma) ∧ (∑ sigma, weights sigma) = 1 ∧
      ∀ i, (∑ sigma, weights sigma * blockChange q (sigma i)) = target i := by
  sorry

/-- The two site and block laws used in the proof of Theorem 2. -/
theorem iid_reference_regular {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n q : ℕ} (hq : 2 ≤ q) (M : Model n)
    (stream : ℕ → Ω → Fin n → Fin q)
    (hobs : ∀ k x, MeasurableSet {ω | stream k ω = x})
    (hiid : ∀ (m : ℕ) (data : Fin m → Fin n → Fin q),
      μ {ω | ∀ i : Fin m, stream i.val ω = data i} =
        ENNReal.ofReal (∏ i : Fin m, siteMass M (data i))) :
    ∀ᵐ ω ∂μ, regular M (fun k => stream k ω) := by
  sorry

/-- Theorem 2, regular model streams admit equally scored alignments with disjoint limiting trees. -/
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
  sorry

/-- Proposition 3, the wrong competing score has positive margin near the polytomy. -/
theorem short_edge_reversal (q : ℕ) (hq : 2 ≤ q) (s mu : ℝ) (hs : 0 < s)
    (hs' : s < 1) (hmu : 0 < mu) (hsmall : mu < s ^ 2 / 2) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      s ^ 4 * (u ^ 2 - 1) + mu * s ^ 2 * (1 + u / (q - 1 : ℝ)) > 0 ∧
      0 < s ^ 2 * u - mu := by
  sorry

/-- Lemma 4, exact overlap bound for mismatches in two finite matchings. -/
theorem mismatch_projection_bound (L : ℕ)
    (A H : Finset (Fin L × Fin L)) (hA : A.Nonempty) (hH : H.Nonempty)
    (different : Fin L × Fin L → Bool) :
    |mismatchMean A different - mismatchMean H different| ≤ projectionError A H := by
  sorry

/-- The reference concentration event transfers to every estimate with the stated pair bound. -/
theorem simultaneous_transfer {X : Type*} (reference empirical truth error sampling : X → X → ℝ)
    (href : ∀ i j, |reference i j - truth i j| ≤ sampling i j)
    (halign : ∀ i j, |empirical i j - reference i j| ≤ error i j) :
    ∀ i j, |empirical i j - truth i j| ≤ error i j + sampling i j := by
  sorry

/-- Theorem 5, the strict four-point certificate follows from simultaneous containment. -/
theorem quartet_certificate {X : Type*} (truth low high : X → X → ℝ)
    (hbound : ∀ i j, low i j ≤ truth i j ∧ truth i j ≤ high i j)
    (a b c d : X) (hcert : quartetCert low high a b c d) :
    quartetCert truth truth a b c d := by
  sorry

/-- Theorem 5, all Cartesian combinations of pair witnesses certify the full split. -/
theorem split_certificate {n : ℕ} (M : Model n) (A : Finset (Fin n))
    (ha : 2 ≤ A.card) (hb : A.card + 2 ≤ n)
    (P Q : Fin n → Fin n → Prop)
    (hp : spans (↑A : Set (Fin n)) P) (hq : spans ((↑A : Set (Fin n))ᶜ) Q)
    (low high : Fin n → Fin n → ℝ)
    (hbound : ∀ i j, low i j ≤ modelDistance M i j ∧ modelDistance M i j ≤ high i j)
    (hcert : ∀ a b c d, P a b → Q c d → quartetCert low high a b c d) :
    internalSplit M A := by
  sorry

/-- The finite independent-reference event used in Theorem 5. -/
theorem simultaneous_reference_hoeffding (n q L : ℕ) (hn : 4 ≤ n) (hq : 2 ≤ q)
    (hL : 0 < L) (M : Model n) (delta : ℝ) (hdelta : 0 < delta) (hdelta' : delta < 1) :
    1 - delta ≤
      ∑ data : Fin L → Fin n → Fin q,
        (if ∀ i j : Fin n, i ≠ j →
          |((Finset.univ.filter fun k : Fin L => data k i ≠ data k j).card : ℝ) / L -
            ((q - 1 : ℝ) / q) * (1 - corr M i j)|
            ≤ Real.sqrt (Real.log (((2 * (n.choose 2) : ℕ) : ℝ) / delta) / (2 * L))
        then ∏ k : Fin L, siteMass M (data k) else 0) := by
  sorry

/-- The certified count bounds normalized false negatives on the same event. -/
theorem recall_from_certified {A : Type*} [DecidableEq A]
    (truth report certified : Finset A) (htrue : 0 < truth.card)
    (h1 : certified ⊆ truth) (h2 : certified ⊆ report) :
    ((truth \ report).card : ℝ) / truth.card ≤
      1 - (certified.card : ℝ) / truth.card := by
  sorry

end AlignmentMarginsChallenge
