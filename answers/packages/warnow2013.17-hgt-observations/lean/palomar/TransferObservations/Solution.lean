module

public import TransferObservations.Main

@[expose] public section

namespace TransferObservationsChallenge

open TransferObservations
/-- Lemma 1, exact internal split length or zero outside the tree. -/
theorem indexExact {α : Type*} [DecidableEq α] [Fintype α]
    (a : α) (T : SplitTree a) (A : Split α)
    (valid : Valid a A) (proper : Internal A) :
    index (treeDistance T) A = if A ∈ T.edges then T.weight A else 0 := by
  exact TransferObservations.indexExact a T A valid proper

/-- Lemma 1, uniform perturbation bound for the signed index. -/
theorem indexPerturbation {α : Type*} [DecidableEq α] [Fintype α]
    (D d : Distance α) (A : Split α) (ξ : ℝ) (proper : Internal A)
    (close : ∀ x y, |D x y - d x y| < ξ) :
    |index D A - index d A| < 2 * ξ := by
  exact TransferObservations.indexPerturbation D d A ξ proper close

/-- Theorem 2, a certified contraction with an edge-radius candidate tree. -/
theorem retainLong {α : Type*} [DecidableEq α] [Fintype α]
    (a : α) (T R : SplitTree a) (D : Distance α) (ξ : ℝ) (positive : 0 < ξ)
    (close : ∀ x y, |D x y - treeDistance T x y| < ξ)
    (edgeRadius : ∀ A ∈ T.edges, Internal A → 4 * ξ < T.weight A → A ∈ R.edges) :
    retain D ξ R.edges ⊆ T.edges ∧
      ∀ A ∈ T.edges, Internal A → 4 * ξ < T.weight A → A ∈ retain D ξ R.edges := by
  exact TransferObservations.retainLong a T R D ξ positive close edgeRadius

/-- Theorem 3's analytic JC step, from mismatch-frequency accuracy
to the uniform distance radius. -/
theorem jcClose (p ph z ξ : ℝ)
    (positive : 0 < ξ) (fid : 0 < z) (low : z ≤ 1 - (4/3) * p)
    (err : |ph - p| ≤ z * min 1 ξ / 4) :
    0 < 1 - (4/3) * ph ∧ |jcDistance ph - jcDistance p| < ξ := by
  exact TransferObservations.jcClose p ph z ξ positive fid low err

/-- Theorem 4, the most recent transfer selects a quartet resolution
for any history in the terminal window. -/
theorem firstTransfer (i : Quartet) (events : List (Taxon × Taxon))
    (valid : ∀ e ∈ events, e.1 ≠ e.2) :
    ∃ G : Gene, terminalOutput i events = some G ∧
      ∀ j : Quartet, displayed G j ↔
        j = (match events with
             | [] => i
             | first :: _ => pairGroup {first.1, first.2}) := by
  exact TransferObservations.firstTransfer i events valid

/-- Theorem 4, characterize the probability region after choosing
an unknown distribution of transfer groups. -/
theorem attainable (q : ℝ) (i : Quartet) (p : Quartet → ℝ)
    (positive : 0 < q) (small : q < 1) :
    (∃ g : Quartet → ℝ, ProbVec g ∧ quartetMix q i g = p) ↔
      ProbVec p ∧ q ≤ p i := by
  exact TransferObservations.attainable q i p positive small

/-- Theorem 4, exact two- and three-way collisions in the observable law. -/
theorem thresholds (q : ℝ) (positive : 0 < q) (small : q < 1) :
    ((∃ (p : Quartet → ℝ) (i j : Quartet), i ≠ j ∧ ProbVec p ∧
        q ≤ p i ∧ q ≤ p j) ↔ q ≤ 1/2) ∧
    ((∃ p : Quartet → ℝ, ProbVec p ∧ ∀ i, q ≤ p i) ↔ q ≤ 1/3) := by
  exact TransferObservations.thresholds q positive small

open MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Simultaneous site noise over any finite family of comparisons. -/
theorem siteNoise {ι : Type*} [Fintype ι] {L : ℕ} (hL : 0 < L)
    (X : ι → Fin L → Ω → ℝ) (p : ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hi : ∀ j, iIndepFun (X j) μ) (hmeas : ∀ j i, AEMeasurable (X j i) μ)
    (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ j i, (∫ z, X j i z ∂μ) = p j) :
    μ.real {ω | ∃ j, t < |(∑ i, X j i ω) / L - p j|} ≤
      Fintype.card ι * (2 * Real.exp (-2 * L * t^2)) := by
  exact TransferObservations.siteNoise hL X p t ht hi hmeas hb he

/-- Theorem 3, failure includes estimates outside the logarithm's domain. -/
theorem jcNoise {ι : Type*} [Fintype ι] {L : ℕ} (hL : 0 < L)
    (X : ι → Fin L → Ω → ℝ) (p : ι → ℝ) (z ξ : ℝ) (hz : 0 < z) (hξ : 0 < ξ)
    (low : ∀ j, z ≤ 1 - (4/3) * p j)
    (hi : ∀ j, iIndepFun (X j) μ) (hmeas : ∀ j i, AEMeasurable (X j i) μ)
    (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ j i, (∫ a, X j i a ∂μ) = p j) :
    μ.real {ω | ∃ j, let v := (∑ i, X j i ω) / L; 1 - (4/3)*v ≤ 0 ∨ ξ ≤ |jcDistance v - jcDistance (p j)|} ≤
      Fintype.card ι * (2 * Real.exp (-(L:ℝ) * z^2 * (min 1 ξ)^2 / 8)) := by
  exact TransferObservations.jcNoise hL X p z ξ hz hξ low hi hmeas hb he

/-- Theorem 5, a transfer pair with a strictly increasing distance
can hit a prescribed mismatch interval only in a short time interval. -/
theorem eventWidth (a b x y D r c t : ℝ)
    (hab : a ≤ b) (hr : 0 < r) (hxy : r * (b-a) ≤ y-x) (hy : y ≤ D)
    (hx : |3/4*(1-Real.exp (-(4*x/3))) - c| ≤ 3*t)
    (hy' : |3/4*(1-Real.exp (-(4*y/3))) - c| ≤ 3*t) :
    b-a ≤ 6*t/(r * Real.exp (-(4*D/3))) := by
  exact TransferObservations.eventWidth a b x y D r c t hab hr hxy hy hx hy'

variable {A : Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Theorem 5, compare the score of a distant proposal to an accurate pilot. -/
theorem supportGap (X Y : Ω → A) (a b c : A) (t q β r : ℝ) (hm : Measurable X)
    (ha : q ≤ μ.real {ω | Y ω = a})
    (hn : μ.real {ω | t < dist (X ω) (Y ω)} ≤ β)
    (hc : μ.real {ω | dist (Y ω) c ≤ 3*t} ≤ r) (hb : dist a b ≤ t) :
    (∫ ω, support t c (X ω) - support t b (X ω) ∂μ) ≤ -(q - 2*β - r) := by
  exact TransferObservations.supportGap X Y a b c t q β r hm ha hn hc hb

/-- Theorem 5, uniform validation risk conditional on a fixed list of proposals. -/
theorem selectClose {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (X Y : Fin N → Ω → A) (a : A) (C : ι → A) (b : ι) (t q β r : ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (ha : ∀ i, q ≤ μ.real {ω | Y i ω = a})
    (hn : ∀ i, μ.real {ω | t < dist (X i ω) (Y i ω)} ≤ β)
    (hc : ∀ j, 3*t < dist a (C j) → ∀ i, μ.real {ω | dist (Y i ω) (C j) ≤ 3*t} ≤ r)
    (hb : dist a (C b) ≤ t) (hp : 0 < q - 2*β - r) :
    μ.real {ω | ∃ j, 3*t < dist a (C j) ∧
      (∑ i, support t (C b) (X i ω)) ≤ ∑ i, support t (C j) (X i ω)} ≤
        Fintype.card ι * Real.exp (-(N:ℝ) * (q - 2*β - r)^2 / 2) := by
  exact TransferObservations.selectClose hN X Y a C b t q β r hm hi ha hn hc hb hp

end TransferObservationsChallenge
