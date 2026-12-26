module
public import F81Alignment.Main
public import F81Alignment.GTRRaw
@[expose] public section
noncomputable section

namespace F81AlignmentChallenge
open F81Alignment
variable {τ σ : Type} [Fintype σ] [DecidableEq σ]

theorem site_split_bound (π : Stationary σ) (c : τ → Option σ) (t : F81Alignment.Tree τ)
    (ht : t.Valid) : siteLikelihood π c t ≤ splitBound π c t := by
  exact F81Alignment.site_split_bound π c t ht

theorem universal_domination (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (A : Alignment τ σ) (t u : F81Alignment.Tree τ) (ht : t.Valid)
    (hct : Covers t) (hcu : Covers u) :
    (∀ i, row (split alphabet A) i = row A i) ∧
      likelihood π A t ≤ likelihood π (split alphabet A) u.zero := by
  exact F81Alignment.universal_domination π alphabet hn ha A t u ht hct hcu

theorem trimmed_universal_domination (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (A : Alignment τ σ) (t u : F81Alignment.Tree τ) (ht : t.Valid)
    (hct : Covers t) (hcu : Covers u) :
    HasNoAllGapColumns (trim (split alphabet A)) ∧
      (∀ i, row (trim (split alphabet A)) i = row A i) ∧
      likelihood π A t ≤ likelihood π (trim (split alphabet A)) u.zero := by
  exact F81Alignment.trimmed_universal_domination π alphabet hn ha A t u ht hct hcu

theorem topology_bounds_iff (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (data : τ → List σ) (t u : F81Alignment.Tree τ) (ht : Covers t) (hu : Covers u) (M : ℝ) :
    IsLikelihoodBound π data t M ↔ IsLikelihoodBound π data u M := by
  exact F81Alignment.topology_bounds_iff π alphabet hn ha data t u ht hu M

theorem profiled_bounds_iff (frequencies : Set (Stationary σ)) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (data : τ → List σ) (t u : F81Alignment.Tree τ) (ht : Covers t) (hu : Covers u) (M : ℝ) :
    (∀ π ∈ frequencies, IsLikelihoodBound π data t M) ↔
      (∀ π ∈ frequencies, IsLikelihoodBound π data u M) := by
  exact F81Alignment.profiled_bounds_iff frequencies alphabet hn ha data t u ht hu M

theorem bounds_iff_no_allgap (π : Stationary σ) (data : τ → List σ)
    (topology : F81Alignment.Tree τ) (M : ℝ) :
    IsLikelihoodBound π data topology M ↔
      ∀ (A : Alignment τ σ) (t : F81Alignment.Tree τ), Fits A data → HasNoAllGapColumns A →
        t.Valid → t.zero = topology.zero → likelihood π A t ≤ M := by
  exact F81Alignment.bounds_iff_no_allgap π data topology M

theorem finite_weighted_mixture_bound {ι : Type} [Fintype ι]
    (π : Stationary σ) (c : τ → Option σ) (weights : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hws : ∑ i, weights i = 1)
    (trees : ι → F81Alignment.Tree τ) (hv : ∀ i, (trees i).Valid) (hc : ∀ i, Covers (trees i))
    (u : F81Alignment.Tree τ) (hu : Covers u) :
    (∑ i, weights i * siteLikelihood π c (trees i)) ≤ splitBound π c u := by
  exact F81Alignment.finite_weighted_mixture_bound π c weights hw hws trees hv hc u hu

end F81AlignmentChallenge


namespace GTRAlignmentChallenge
open GTRAlignment

theorem raw_pair_bound (G : Generator) (t : NNReal) (a b : State) (hab : a ≠ b) :
    G.freq.prob a * G.transition t a b ≤
      G.freq.prob a * G.freq.prob b / (G.freq.prob a + G.freq.prob b) := GTRAlignment.raw_pair_bound G t a b hab

theorem raw_wrong_quartet_bound (G : Generator) (l : QuartetLengths)
    (A : Alignment) (hf : Fits A) : G.pruningLikelihood l A ≤ 15 / 1024 :=
  GTRAlignment.raw_wrong_quartet_bound G l A hf

theorem raw_witness_score_lower :
    (253 / 2048 : ℝ) ^ 2 * (255 / 256) ^ 8 ≤ witnessRawScore := GTRAlignment.raw_witness_score_lower

theorem raw_optimization_bounds_differ :
    (∀ (G : Generator) (l : QuartetLengths) (A : Alignment),
      Fits A → G.pruningLikelihood l A ≤ 15 / 1024) ∧
    Fits witnessAlignment ∧ NoAllGapColumns witnessAlignment ∧
    (∀ a, 0 < witnessFrequencies a) ∧ (∑ a, witnessFrequencies a) = 1 ∧
    (∀ a b : State, a ≠ b → 0 < K2P.rates a b) ∧
    (∀ a, ∑ b, K2P.rates a b = 0) ∧
    (∀ a b, K2P.rates a b = K2P.rates b a) ∧
    0 < witnessCentral ∧ 0 < witnessPendant ∧ 15 / 1024 < witnessRawScore := GTRAlignment.raw_optimization_bounds_differ

end GTRAlignmentChallenge
