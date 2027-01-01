module

public import CriticalCensus.Main

@[expose] public noncomputable section

open CriticalCensus

namespace CriticalCensusChallenge

open scoped Classical

theorem irreducible_census {d b : ℕ} {M : Channel (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hs : Below b M) :
    Forgets b M Set.univ ∧
    (∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      distance b M n i j ≤ D / Real.sqrt ((n:ℝ)+1)) ∧
    (AtBoundary b M → ∃ (i j : Fin (d+1)) (c : ℝ), 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c / Real.sqrt ((n:ℝ)+1) ≤ distance b M n i j) := by
  exact @CriticalCensus.irreducible_census d b M hd hb hM hi hs

theorem irreducible_profile {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hs : Below b M) :
    ∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n ≥ N, ∀ i j,
      |distance b M n i j - PairProfile (dual b M) (innovation M π) n
        (centered b π 0 [i]) (centered b π 0 [j])| ≤ D / ((n:ℝ)+1) := by
  exact @CriticalCensus.irreducible_profile d b M π hd hb hM hi hπ hs

theorem census_classification {q d b : ℕ} {M : Channel q} {e : Fin (d+1) ↪ Fin q}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M (Set.range e))
    (hi : IrreducibleChannel (restricted M e)) :
    Forgets b M Set.univ ↔ Below b (restricted M e) ∧
      spectralBound (transientMatrix b M (Set.range e)) := by
  exact @CriticalCensus.census_classification q d b M e hb hM hR hi

theorem strict_separation {q b : ℕ} {M : Channel q} (hb : 2 ≤ b) (hM : Stochastic M)
    (hg : ¬ Below b M) :
    ∃ (i j : Fin q) (ε : ℝ), 0 < ε ∧ ∀ n : ℕ, ε ≤ distance b M n i j := by
  exact @CriticalCensus.strict_separation q b M hb hM hg

theorem stationary_exists {q : ℕ} {M : Channel q} (hq : 0 < q) (hM : Stochastic M)
    (hi : IrreducibleChannel M) : ∃ π, Stationary M π := by
  exact @CriticalCensus.stationary_exists q M hq hM hi

theorem positive_power {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hπ : Stationary M π) (hbound : Below b M) : Primitive M := by
  exact @CriticalCensus.positive_power d b M π hd hb hM hi hπ hbound

theorem stride_control {d : ℕ} (hd : 0 < d) (B : Channel d) (hs : spectralBound B) :
    ∃ D : ℝ, 0 < D ∧ ∀ s n : ℕ, d * s ≤ n → ∀ v : Vec d,
      ‖(B ^ n).mulVec v‖ ^ 2 ≤
        D * ∑ p ∈ Finset.range d, ‖(B ^ (n - (p+1)*s)).mulVec v‖ ^ 2 := by
  exact @CriticalCensus.stride_control d hd B hs

theorem energy_identity {d : ℕ} (B W : Channel d) (r : ℕ) (v : Vec d) :
    energy B W r v = form (gramian B W r) v := by
  exact @CriticalCensus.energy_identity d B W r v

theorem control_energy {d : ℕ} (hd : 0 < d) (B W : Channel d) {H : ℕ}
    (hH : 0 < H) (hs : spectralBound B) (ho : observed B W H) :
    ∃ K : ℝ, 0 < K ∧ leverage B W H K := by
  exact @CriticalCensus.control_energy d hd B W H hH hs ho

theorem block_covariance {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π) (h : ℕ) (u : Vec d) :
    (∑ i, π i * variance (forest b M) b π h u i) =
      form (gramian (dual b M) (innovation M π) h) u := by
  exact @CriticalCensus.block_covariance d b M π hb hM hπ h u

theorem survival_step {q : ℕ} {b : ℕ} {M : Channel q} (hM : Stochastic M)
    (R : Set (Fin q)) (n : ℕ) (i : Fin q) :
    survival b M R (n+1) i =
      1 - (1 - ∑ j, M i j * survival b M R n j)^b := by
  exact @CriticalCensus.survival_step q b M hM R n i

theorem extinction_criterion {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M R) :
    Extinct b M R ↔ ¬ Expanding b M R := by
  exact @CriticalCensus.extinction_criterion q b M R hb hM hR

theorem census_reduction {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ Extinct b M R := by
  exact @CriticalCensus.census_reduction q b M R hM hne hR hF

theorem transient_threshold {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ spectralBound (transientMatrix b M R) := by
  exact @CriticalCensus.transient_threshold q b M R hb hM hne hR hF

theorem critical_erasure {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) * ((1 / Real.sqrt b)^2) = 1 ∧
    Stochastic (erasure (1 / Real.sqrt b)) ∧
    ¬ Forgets b (erasure (1 / Real.sqrt b)) Set.univ := by
  exact @CriticalCensus.critical_erasure b hb

end CriticalCensusChallenge
