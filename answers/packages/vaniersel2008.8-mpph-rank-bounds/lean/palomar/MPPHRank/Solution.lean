module

public import MPPHRank.Results

public section

namespace MPPHRankChallenge

open MPPHRank

variable {I S K : Type*} [Fintype I] [Fintype S]

theorem affine_rank [Field K] (H : Finset (Hap S)) (hH : FourGameteFree H) :
    (affineH (K := K) H).rank = H.card := by
  exact MPPHRank.affine_rank H hH

theorem rank_identities (G : GenoTable I S) (a b : I → Hap S)
    (hP : Phases G a b) :
    (alleleMatrix G).rank + bipartiteCount a b = (phaseH a b).card ∧
    (heteroMatrix G).rank + (pieces a b).card = (phaseH a b).card := by
  exact MPPHRank.rank_identities G a b hP

theorem dependencies_and_bridges (G : GenoTable I S) (a b : I → Hap S)
    (hP : Phases G a b) (hD : Function.Injective G) :
    (∀ U, U.Nonempty → (∀ i ∈ U, IsHetero G i) →
      (Dependency G U ↔ ∀ h, Even (pairIncidence a b U h))) ∧
    (∀ i, Coloop G i ↔ Bridge a b i) := by
  exact MPPHRank.dependencies_and_bridges G a b hP hD

theorem feasible_output_bounds (g : ℕ) (G : GenoTable I S) (a b : I → Hap S)
    (hP : Phases G a b) (hD : Function.Injective G) (hg : 4 ≤ g)
    (he : Even g) (hC : ∀ U, Circuit G U → Even U.card → g ≤ U.card) :
    let N := (phaseH a b).card
    let r := (alleleMatrix G).rank
    let s := (heteroMatrix G).rank
    let B := coloopCount G
    let t := forcedCount G
    N ≤ r + s ∧ N ≤ 2 * r - t ∧
      N ≤ r + (r + (g - 2) * B - t) / (g - 1) := by
  exact MPPHRank.feasible_output_bounds g G a b hP hD hg he hC

theorem bridge_free_approximation (g : ℕ) (G : GenoTable I S) (a b : I → Hap S)
    (H : Finset (Hap S)) (hP : Phases G a b) (hD : Function.Injective G)
    (hH : Explains G H) (hB : coloopCount G = 0) (hg : 4 ≤ g)
    (he : Even g) (hC : ∀ U, Circuit G U → Even U.card → g ≤ U.card) :
    (g - 1) * (phaseH a b).card ≤ g * H.card := by
  exact MPPHRank.bridge_free_approximation g G a b H hP hD hH hB hg he hC

theorem sharp_cycle_family (g q : ℕ) (hg : 4 ≤ g) (he : Even g) (hq : 0 < q) :
    let G := cycleTable g q
    Function.Injective G ∧ coloopCount G = 0 ∧
    (alleleMatrix G).rank = (g - 1) * q ∧
    (heteroMatrix G).rank = (g - 1) * q ∧
    (∀ U, Circuit G U → g ≤ U.card) ∧ (∃ U, Circuit G U ∧ U.card = g) ∧
    FeasibleBudget G ((g - 1) * q + 1) ∧ ¬ FeasibleBudget G ((g - 1) * q) ∧
    (∃ a b, Phases G a b ∧ (phaseH a b).card = g * q) := by
  exact MPPHRank.sharp_cycle_family g q hg he hq

theorem cover_cost_shift (n : ℕ) (E : EdgeSet n)
    (hE : ∀ e ∈ E, e.1 < e.2) (B : ℕ) :
    FeasibleBudget (coverTable E) (n + E.card + B) ↔
      ∃ C : Finset (Fin n), IsCover E C ∧ C.card ≤ B := by
  exact MPPHRank.cover_cost_shift n E hE B

theorem cover_distortion (v e τ N : ℕ) (eps : ℚ) (heps : 0 ≤ eps)
    (hcard : 2 * e = 3 * v) (hcover : e ≤ 3 * τ)
    (hbase : v + e ≤ N)
    (hN : (N : ℚ) ≤ (1 + eps) * ((v + e + τ : ℕ) : ℚ)) :
    ((N - (v + e) : ℕ) : ℚ) ≤ (1 + 6 * eps) * (τ : ℚ) := by
  exact MPPHRank.cover_distortion v e τ N eps heps hcard hcover hbase hN

end MPPHRankChallenge
