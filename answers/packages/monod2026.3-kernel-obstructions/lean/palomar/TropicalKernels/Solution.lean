import TropicalKernels

/-! Proofs for the tropical kernel statements. -/

open scoped BigOperators

namespace TropicalKernelsChallenge
open TropicalKernels
noncomputable section

theorem finite_metric_caterpillar_embedding {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → α → ℝ) (hD : MetricArray D) :
    (∀ i, StrictUltrametric (caterpillar (embeddedHeights D (radius D) i))) ∧
    ∀ i j, tropicalDist (caterpillar (embeddedHeights D (radius D) i))
      (caterpillar (embeddedHeights D (radius D) j)) = D i j := by
  exact TropicalKernels.finite_metric_caterpillar_embedding D hD

theorem normalize_strict_heights {q : ℕ} (h : Fin q → ℝ) (hh : StrictHeights h)
    (a : Fin q) (C : ℝ) (hC : h a ≤ C) :
    StrictHeights (fun k => h k - h a + C) ∧ (h a - h a + C = C) := by
  exact TropicalKernels.normalize_strict_heights h hh a C hC

theorem normalization_preserves_distance {q : ℕ} (h g : Fin q → ℝ)
    (a : Fin q) (C : ℝ) :
    tropicalDist (caterpillar (fun k => h k - h a + C))
      (caterpillar (fun k => g k - g a + C)) =
        tropicalDist (caterpillar h) (caterpillar g) := by
  exact TropicalKernels.normalization_preserves_distance h g a C

theorem bipartite_metric (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    MetricArray (bipartiteDist m r) := by
  exact TropicalKernels.bipartite_metric m r hr

theorem bipartite_weight_zero (m : ℕ) :
    (∑ i : Fin 2 × Fin m, bipartiteWeight m i) = 0 := by
  exact TropicalKernels.bipartite_weight_zero m

theorem bipartite_radial_quadratic (m : ℕ) (r : ℝ) (ψ : ℝ → ℝ) :
    qform (fun i j => ψ (bipartiteDist m r i j)) (bipartiteWeight m) =
      2 * (m : ℝ) * (ψ 0 + ((m : ℝ) - 1) * ψ (2 * r) - (m : ℝ) * ψ r) := by
  exact TropicalKernels.bipartite_radial_quadratic m r ψ

theorem radial_drop_threshold (m : ℕ) (hm : 0 < m) (a b c : ℝ)
    (hbc : c < b) (hbound : (a - c) / (b - c) < m) :
    2 * (m : ℝ) * (a + ((m : ℝ) - 1) * c - (m : ℝ) * b) < 0 := by
  exact TropicalKernels.radial_drop_threshold m hm a b c hbc hbound

theorem two_scale_metric (m : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ 2 * b) :
    MetricArray (twoScaleDist m a b) := by
  exact TropicalKernels.two_scale_metric m a b ha hb hab

theorem two_scale_radial_quadratic (m : ℕ) (a b : ℝ) (ψ : ℝ → ℝ) :
    qform (fun i j => ψ (twoScaleDist m a b i j)) (bipartiteWeight m) =
      2 * (m : ℝ) * (ψ 0 + ((m : ℝ) - 1) * ψ a - (m : ℝ) * ψ b) := by
  exact TropicalKernels.two_scale_radial_quadratic m a b ψ

theorem equality_kernel_gram {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (c : α → ℝ) :
    qform (fun i j => if f i = f j then 1 else 0) c =
      ∑ b : β, (∑ i : α, if f i = b then c i else 0) ^ 2 := by
  exact TropicalKernels.equality_kernel_gram f c

theorem metric_universal_nugget_iff (ψ : ℝ → ℝ) :
    MetricUniversalPSD ψ ↔
      0 ≤ ψ 1 ∧ ψ 1 ≤ ψ 0 ∧ ∀ r, 0 < r → ψ r = ψ 1 := by
  exact TropicalKernels.metric_universal_nugget_iff ψ

theorem caterpillar_universal_nugget_iff (ψ : ℝ → ℝ) :
    CaterpillarUniversalPSD ψ ↔
      0 ≤ ψ 1 ∧ ψ 1 ≤ ψ 0 ∧ ∀ r, 0 < r → ψ r = ψ 1 := by
  exact TropicalKernels.caterpillar_universal_nugget_iff ψ

theorem universal_radial_constant (ψ : ℝ → ℝ) (hcont : ContinuousAt ψ 0)
    (hψ : CaterpillarUniversalPSD ψ) :
    0 ≤ ψ 0 ∧ ∀ r, 0 ≤ r → ψ r = ψ 0 := by
  exact TropicalKernels.universal_radial_constant ψ hcont hψ

theorem cube_certificate (x y : Fin 3 → ℝ) :
    SpanCertificate (cubeCoordinates x) (cubeCoordinates y) (cubeDistance x y) := by
  exact TropicalKernels.cube_certificate x y

theorem finite_cube_caterpillar_embedding {α : Type*} [Fintype α]
    (x : α → Fin 3 → ℝ) (q : ℕ) (hq : 6 ≤ q) :
    (∀ i, StrictUltrametric (caterpillar (@cubeHeights q (x i) (cubeRadius x)))) ∧
    ∀ i j, tropicalDist (caterpillar (@cubeHeights q (x i) (cubeRadius x)))
      (caterpillar (@cubeHeights q (x j) (cubeRadius x))) = cubeDistance (x i) (x j) := by
  exact TropicalKernels.finite_cube_caterpillar_embedding x q hq

theorem no_universal_exponential (p lam : ℝ) (hp : 0 < p) (hlam : 0 < lam) :
    ¬ CaterpillarUniversalPSD (fun r => Real.exp (-lam * r ^ p)) := by
  exact TropicalKernels.no_universal_exponential p lam hp hlam

theorem all_power_negative_type_failure (p : ℝ) (hp : 0 < p) :
    ∃ m : ℕ, 0 < m ∧
      0 < qform (fun i j => (bipartiteDist m 1 i j) ^ p) (bipartiteWeight m) := by
  exact TropicalKernels.all_power_negative_type_failure p hp

theorem power_negative_type_threshold (p : ℝ) (hp : 0 < p) (m : ℕ)
    (hm : (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) < m) :
    0 < qform (fun i j => (bipartiteDist m 1 i j) ^ p) (bipartiteWeight m) := by
  exact TropicalKernels.power_negative_type_threshold p hp m hm

theorem witness_certificate (i j : Fin 8) :
    SpanCertificate (witness i) (witness j) (witnessDistance i j) := by
  exact TropicalKernels.witness_certificate i j

theorem witness_distance (i j : Fin 8) :
    tropicalDist (witness i) (witness j) = witnessDistance i j := by
  exact TropicalKernels.witness_distance i j

theorem witness_weight_zero : (∑ i : Fin 8, witnessWeight i) = 0 := by
  exact TropicalKernels.witness_weight_zero

theorem witness_negative_type_quadratic : qform witnessDistance witnessWeight = 4 := by
  exact TropicalKernels.witness_negative_type_quadratic

theorem witness_kernel_polynomial (q : ℝ) :
    qform (fun i j => q ^ witnessExponent i j) witnessWeight =
      2 * (q - 1) * (8 * q ^ 2 + 199 * q - 205) := by
  exact TropicalKernels.witness_kernel_polynomial q

theorem witness_kernel_negative (q : ℝ) (hlo : 199 / 200 ≤ q) (hhi : q < 1) :
    qform (fun i j => q ^ witnessExponent i j) witnessWeight < 0 := by
  exact TropicalKernels.witness_kernel_negative q hlo hhi

theorem witness_laplace_every_bandwidth (lam : ℝ) (hlam : 0 < lam) :
    qform (fun i j => Real.exp (-lam * tropicalDist
      (fun k => (1 / (1000 * lam)) * witness i k + 3 / (1000 * lam))
      (fun k => (1 / (1000 * lam)) * witness j k + 3 / (1000 * lam))))
        witnessWeight < 0 := by
  exact TropicalKernels.witness_laplace_every_bandwidth lam hlam

theorem witness_ultrametric (i : Fin 8) :
    Ultrametric ((fun k => witness i k + 3) ∘ edge4Index) ∧
      ∀ e : Edge 4, 0 < witness i (edge4Index e) + 3 := by
  exact TropicalKernels.witness_ultrametric i

theorem witness_laws_probability :
    (∀ i, 0 ≤ positiveLaw i) ∧ (∑ i, positiveLaw i) = 1 ∧
    (∀ i, 0 ≤ negativeLaw i) ∧ (∑ i, negativeLaw i) = 1 := by
  exact TropicalKernels.witness_laws_probability

theorem witness_negative_energy : energy witnessDistance positiveLaw negativeLaw = -4 / 625 := by
  exact TropicalKernels.witness_negative_energy

theorem binary_certificate (i j : Fin 8) :
    SpanCertificate (binaryWitness i) (binaryWitness j) (binaryDistance i j) := by
  exact TropicalKernels.binary_certificate i j

theorem binary_distance (i j : Fin 8) :
    tropicalDist (binaryWitness i) (binaryWitness j) = binaryDistance i j := by
  exact TropicalKernels.binary_distance i j

theorem binary_witness_strict (i : Fin 8) :
    StrictUltrametric (binaryWitness i ∘ edge4Index) := by
  exact TropicalKernels.binary_witness_strict i

theorem binary_negative_type_quadratic :
    qform binaryDistance witnessWeight = 171 / 100 := by
  exact TropicalKernels.binary_negative_type_quadratic

theorem binary_negative_energy : energy binaryDistance positiveLaw negativeLaw = -171 / 62500 := by
  exact TropicalKernels.binary_negative_energy

theorem extended_binary_distance (n : ℕ) (hn : 4 ≤ n) (i j : Fin 8) :
    tropicalDist (@extendedBinary n i) (@extendedBinary n j) = binaryDistance i j := by
  exact TropicalKernels.extended_binary_distance n hn i j

theorem extended_binary_strict (n : ℕ) (hn : 4 ≤ n) (i : Fin 8) :
    StrictUltrametric (@extendedBinary n i) := by
  exact TropicalKernels.extended_binary_strict n hn i

theorem all_taxa_binary_not_CND (n : ℕ) (hn : 4 ≤ n) :
    ¬ CND (fun i j => tropicalDist (@extendedBinary n i) (@extendedBinary n j)) := by
  exact TropicalKernels.all_taxa_binary_not_CND n hn

theorem tripod_certificate (i j : Fin 4) :
    SpanCertificate (tripod i) (tripod j) (tripodDistance i j) := by
  exact TropicalKernels.tripod_certificate i j

theorem tripod_square_failure :
    (∑ i : Fin 4, tripodWeight i) = 0 ∧
    qform (fun i j => (tropicalDist (tripod i) (tripod j)) ^ 2) tripodWeight = 6 := by
  exact TropicalKernels.tripod_square_failure

theorem tripod_positive_ultrametric :
    (∀ i k, 0 < tripod i k + 2) ∧ ∀ i,
      tripod i 0 + 2 ≤ max (tripod i 1 + 2) (tripod i 2 + 2) ∧
      tripod i 1 + 2 ≤ max (tripod i 0 + 2) (tripod i 2 + 2) ∧
      tripod i 2 + 2 ≤ max (tripod i 0 + 2) (tripod i 1 + 2) := by
  exact TropicalKernels.tripod_positive_ultrametric

theorem centered_shift {ι : Type*} [Fintype ι] [Nonempty ι]
    (u : ι → ℝ) (a : ℝ) : centered (fun i => u i + a) = centered u := by
  exact TropicalKernels.centered_shift u a

theorem centered_projective_injective {ι : Type*} [Fintype ι] [Nonempty ι]
    (u v : ι → ℝ) :
    centered u = centered v ↔ ∃ a : ℝ, ∀ i, u i = v i + a := by
  exact TropicalKernels.centered_projective_injective u v

theorem centered_permutation {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (e : ι ≃ ι) : centered (u ∘ e) = centered u ∘ e := by
  exact TropicalKernels.centered_permutation u e

end
end TropicalKernelsChallenge
