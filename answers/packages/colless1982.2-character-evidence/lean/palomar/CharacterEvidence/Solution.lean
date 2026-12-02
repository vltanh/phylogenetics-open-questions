import CharacterEvidence.Main

open CharacterEvidence

namespace CharacterEvidenceChallenge

theorem quartet_formula (r s : ℝ) (hr : 0 < r) (hr₁ : r < 1)
    (hs : 0 < s) (hs₁ : s < 1) :
    quartetPattern r s compatiblePattern = matching r s ∧
    quartetPattern r s incompatiblePattern = mismatching r ∧
    matching r s / mismatching r = 1 + 4 * r^2 * (1 - s) / (1 - r^2)^2 ∧
    1 < matching r s / mismatching r :=
  CharacterEvidence.quartet_formula r s hr hr₁ hs hs₁

theorem homogeneous_monotone :
    StrictMonoOn (fun r : ℝ => matching r r / mismatching r) (Set.Ioo 0 1) :=
  CharacterEvidence.homogeneous_monotone

theorem copy_correlation (p c : ℝ) (hp : 0 < p) (hp₁ : p < 1)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (twoPositions p c - p^2) / (p * (1 - p)) = c :=
  CharacterEvidence.copy_correlation p c hp hp₁ hc₀ hc₁

theorem copy_range (m : ℕ) (hm : 2 ≤ m) (a b : ℝ) (hb : 0 < b)
    (hba : b < a) (ha : a < 1) :
    {t | ∃ w : Profile m → ℝ, ProfileLaw w ∧
      t = likelihood w a / likelihood w b} = Set.Icc (a / b) ((a / b)^m) :=
  CharacterEvidence.copy_range m hm a b hb hba ha

theorem block_profile_bounds (m k : ℕ) (hm : 2 ≤ m)
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∀ x : Profile m, blockCount x = k →
      balancedShare m k ≤ pairShare x ∧ pairShare x ≤ concentratedShare m k) ∧
    (∃ x : Profile m, blockCount x = k ∧ pairShare x = balancedShare m k) ∧
    (∃ x : Profile m, blockCount x = k ∧ pairShare x = concentratedShare m k) :=
  CharacterEvidence.block_profile_bounds m k hm hk hkm

theorem sharp_interval (m : ℕ) (hm : 2 ≤ m) (a b c : ℝ)
    (hb : 0 < b) (hba : b < a) (ha : a < 1) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    ∃ low high,
      IsLeast (candidateRatios m a b c) low ∧
      IsGreatest (candidateRatios m a b c) high ∧
      feasibleRatios m a b c = Set.Icc low high :=
  CharacterEvidence.sharp_interval m hm a b c hb hba ha hc₀ hc₁

theorem six_character_decisions :
    let a := (17 / 256 : ℝ)
    let b := (9 / 256 : ℝ)
    let strong := (193 / 49 : ℝ)
    let lowerWitness := (a + 4*a^6) / (b + 4*b^6)
    let upperWitness := (a/b)^3
    let maxAtHalf := (3*a^2 + 5*a^3) / (3*b^2 + 5*b^3)
    lowerWitness ∈ feasibleRatios 6 a b (1/5) ∧
    upperWitness ∈ feasibleRatios 6 a b (1/5) ∧
    lowerWitness < strong ∧ strong < upperWitness ∧
    IsGreatest (feasibleRatios 6 a b (1/2)) maxAtHalf ∧
    maxAtHalf < strong :=
  CharacterEvidence.six_character_decisions

end CharacterEvidenceChallenge
