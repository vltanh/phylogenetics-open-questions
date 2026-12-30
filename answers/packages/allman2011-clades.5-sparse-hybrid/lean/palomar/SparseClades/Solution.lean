module

public import SparseClades

@[expose] public section

namespace SparseCladesChallenge
open Finset Filter Topology MeasureTheory

theorem source_term_iff {α : Type*} [DecidableEq α] (A C D : Finset α) (a b : α)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hCA : Disjoint C A) :
    (D \ A = C ∧ a ∈ D ∧ b ∉ D) ↔
      ∃ E ⊆ A \ {a, b}, D = E ∪ {a} ∪ C := by
  exact SparseClades.source_term_iff A C D a b ha hb hab hCA

theorem coefficient_abs_le_one {α : Type*} [DecidableEq α] (A C D : Finset α) (a b : α) :
    |coefficient A C a b D| ≤ 1 := by
  exact SparseClades.coefficient_abs_le_one A C D a b

theorem grouped_identity {α : Type*} [DecidableEq α] (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a b : α) :
    invariant S p A C a b = bucket S p A C a - bucket S p A C b := by
  exact SparseClades.grouped_identity S p A C a b

theorem support_reduction {α : Type*} [DecidableEq α] (S K : Finset (Finset α)) (p : Finset α → ℝ)
    (hKS : K ⊆ S) (hp : ∀ D ∈ S, D ∉ K → p D = 0)
    (A C : Finset α) (a b : α) :
    invariant S p A C a b = invariant K p A C a b := by
  exact SparseClades.support_reduction S K p hKS hp A C a b

theorem missing_bucket_zero {α : Type*} [DecidableEq α] (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a b : α) (hC : C.Nonempty)
    (hmiss : C ∉ outsideBuckets S A) : invariant S p A C a b = 0 := by
  exact SparseClades.missing_bucket_zero S p A C a b hC hmiss

theorem pass_iff_sparse {α : Type*} [DecidableEq α] (U : Finset α) (S : Finset (Finset α))
    (p : Finset α → ℝ) (A : Finset α) (τ : ℝ) (hτ : 0 ≤ τ) :
    Pass U S p A τ ↔ SparsePass U S p A τ := by
  exact SparseClades.pass_iff_sparse U S p A τ hτ

theorem invariant_sub {α : Type*} [DecidableEq α] (S : Finset (Finset α)) (p q : Finset α → ℝ)
    (A C : Finset α) (a b : α) :
    invariant S p A C a b - invariant S q A C a b =
      invariant S (fun D => p D - q D) A C a b := by
  exact SparseClades.invariant_sub S p q A C a b

theorem invariant_error_bound {α : Type*} [DecidableEq α] (S : Finset (Finset α)) (p q : Finset α → ℝ)
    (A C : Finset α) (a b : α) :
    |invariant S p A C a b - invariant S q A C a b| ≤ l1Error S p q := by
  exact SparseClades.invariant_error_bound S p q A C a b

theorem bucket_count_bound {α : Type*} [DecidableEq α] (S : Finset (Finset α)) (A : Finset α) :
    (outsideBuckets S A).card ≤ S.card := by
  exact SparseClades.bucket_count_bound S A

theorem coordinate_update_bound {α : Type*} [DecidableEq α] (U : Finset α) (K : Finset (Finset α))
    (hK : ∀ D ∈ K, D ⊆ U) :
    coordinateUpdates K ≤ K.card * K.card * U.card := by
  exact SparseClades.coordinate_update_bound U K hK

theorem empirical_score {α : Type*} [DecidableEq α] {ι : Type*} [Fintype ι] (S : Finset (Finset α))
    (w : ι → ℝ) (trees : ι → Finset (Finset α))
    (hS : ∀ i, trees i ⊆ S) (A C : Finset α) (a b : α) :
    invariant S (empirical w trees) A C a b =
      ∑ i, w i * treeScore (trees i) A C a b := by
  exact SparseClades.empirical_score S w trees hS A C a b

theorem tree_score_bound {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (A C : Finset α) (a b : α) :
    |treeScore H A C a b| ≤ (H.card : ℝ) := by
  exact SparseClades.tree_score_bound H A C a b

theorem range_bound_iff {α : Type*} [DecidableEq α] (A : Finset α) (z : α → ℝ) (lo hi : α) (τ : ℝ)
    (hlo : lo ∈ A) (hhi : hi ∈ A)
    (hmin : ∀ a ∈ A, z lo ≤ z a) (hmax : ∀ a ∈ A, z a ≤ z hi) :
    (∀ a ∈ A, ∀ b ∈ A, |z a - z b| ≤ τ) ↔ z hi - z lo ≤ τ := by
  exact SparseClades.range_bound_iff A z lo hi τ hlo hhi hmin hmax

theorem sharp_single_clade (t : ℝ) :
    invariant ({({0, 2} : Finset ℕ)} : Finset (Finset ℕ)) (fun _ => t)
      {0, 1} {2} 0 1 = t := by
  exact SparseClades.sharp_single_clade t

theorem profile_support_bound {α : Type*} [DecidableEq α] {ι : Type*} [Fintype ι]
    (trees : ι → Finset (Finset α)) (B : ℕ)
    (hB : ∀ i, (trees i).card ≤ B) :
    (Finset.univ.biUnion trees).card ≤ Fintype.card ι * B := by
  exact SparseClades.profile_support_bound trees B hB

theorem compatible_symm {α : Type*} [DecidableEq α] (A B : Finset α)
    (h : Compatible A B) : Compatible B A := by
  exact SparseClades.compatible_symm A B h

theorem conflict_filter_laminar {α : Type*} [DecidableEq α]
    (R : Finset (Finset α)) : Laminar (conflictFilter R) := by
  exact SparseClades.conflict_filter_laminar R

theorem conflict_filter_eq {α : Type*} [DecidableEq α] (R : Finset (Finset α)) (hR : Laminar R) :
    conflictFilter R = R := by
  exact SparseClades.conflict_filter_eq R hR

theorem hybrid_laminar {α : Type*} [DecidableEq α] (U : Finset α) (S : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) : Laminar (hybrid U S q τ) := by
  exact SparseClades.hybrid_laminar U S q τ

theorem anchors_retained {α : Type*} [DecidableEq α] (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) (hA : Laminar (anchors K q τ)) :
    anchors K q τ ⊆ conflictFilter (preliminary U S K q τ) := by
  exact SparseClades.anchors_retained U S K q τ hA

theorem threshold_sound (p q τ : ℝ) (he : |q - p| ≤ τ)
    (hhigh : (1 : ℝ) / 3 + τ < q) : (1 : ℝ) / 3 < p := by
  exact SparseClades.threshold_sound p q τ he hhigh

theorem positive_observed (p q τ : ℝ) (he : |q - p| ≤ τ)
    (hp : τ < p) : 0 < q := by
  exact SparseClades.positive_observed p q τ he hp

theorem zero_passes (x y τ : ℝ) (hy : y = 0) (he : |x - y| ≤ τ) :
    |x| ≤ τ := by
  exact SparseClades.zero_passes x y τ hy he

theorem gap_rejects (x y τ : ℝ) (he : |x - y| ≤ τ)
    (hgap : 2 * τ < |y|) : τ < |x| := by
  exact SparseClades.gap_rejects x y τ he hgap

theorem preliminary_exact {α : Type*} [DecidableEq α] (U : Finset α) (S H : Finset (Finset α))
    (p q : Finset α → ℝ) (τ : ℝ)
    (hHS : H ⊆ S) (hH : Laminar H)
    (hfreq : ∀ A ∈ S, |q A - p A| ≤ τ)
    (hpositive : ∀ A ∈ H, τ < p A)
    (hsafe : ∀ A ∈ S, A ∉ H → p A ≤ (1 : ℝ) / 3)
    (hzero : ∀ A ∈ H, ∀ C a b, Admissible U A C a b →
      invariant S p A C a b = 0)
    (hgap : ∀ A ∈ S, A ∉ H → ∃ C a b, Admissible U A C a b ∧
      2 * τ < |invariant S p A C a b|)
    (herror : ∀ A ∈ S, ∀ C a b, Admissible U A C a b →
      |invariant S q A C a b - invariant S p A C a b| ≤ τ) :
    preliminary U S (candidates S q) q τ = H := by
  exact SparseClades.preliminary_exact U S H p q τ hHS hH hfreq hpositive hsafe hzero hgap herror

theorem hybrid_exact {α : Type*} [DecidableEq α] (U : Finset α) (S H : Finset (Finset α))
    (p q : Finset α → ℝ) (τ : ℝ)
    (hHS : H ⊆ S) (hH : Laminar H)
    (hfreq : ∀ A ∈ S, |q A - p A| ≤ τ)
    (hpositive : ∀ A ∈ H, τ < p A)
    (hsafe : ∀ A ∈ S, A ∉ H → p A ≤ (1 : ℝ) / 3)
    (hzero : ∀ A ∈ H, ∀ C a b, Admissible U A C a b →
      invariant S p A C a b = 0)
    (hgap : ∀ A ∈ S, A ∉ H → ∃ C a b, Admissible U A C a b ∧
      2 * τ < |invariant S p A C a b|)
    (herror : ∀ A ∈ S, ∀ C a b, Admissible U A C a b →
      |invariant S q A C a b - invariant S p A C a b| ≤ τ) :
    hybrid U S q τ = H := by
  exact SparseClades.hybrid_exact U S H p q τ hHS hH hfreq hpositive hsafe hzero hgap herror

theorem pass_support_iff {α : Type*} [DecidableEq α] (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (A : Finset α) (τ : ℝ)
    (hKS : K ⊆ S) (hzero : ∀ D ∈ S, D ∉ K → q D = 0) :
    Pass U S q A τ ↔ Pass U K q A τ := by
  exact SparseClades.pass_support_iff U S K q A τ hKS hzero

theorem hybrid_support_eq {α : Type*} [DecidableEq α] (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ)
    (hKS : K ⊆ S) (hzero : ∀ D ∈ S, D ∉ K → q D = 0)
    (hpos : ∀ D ∈ K, 0 < q D) :
    hybrid U S q τ = hybrid U K q τ := by
  exact SparseClades.hybrid_support_eq U S K q τ hKS hzero hpos

section
variable {α : Type*}

theorem simultaneous_second_moment_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (err : Ω → J → ℝ) (τ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hτ : 0 ≤ τ) :
    τ ^ 2 * badMass w err τ ≤
      ∑ j, weightedMean w (fun ω => (err ω j) ^ 2) := by
  exact SparseClades.simultaneous_second_moment_bound w err τ hw hτ

theorem sum_second_moment_identity {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (x : ι → Ω → ℝ) :
    weightedMean w (fun ω => (∑ i, x i ω) ^ 2) =
      ∑ i, ∑ j, weightedMean w (fun ω => x i ω * x j ω) := by
  exact SparseClades.sum_second_moment_identity w x

theorem uncorrelated_sum_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (x : ι → Ω → ℝ) (B : ℝ)
    (hcross : ∀ i j, i ≠ j → weightedMean w (fun ω => x i ω * x j ω) = 0)
    (hdiag : ∀ i, weightedMean w (fun ω => (x i ω) ^ 2) ≤ B ^ 2) :
    weightedMean w (fun ω => (∑ i, x i ω) ^ 2) ≤
      (Fintype.card ι : ℝ) * B ^ 2 := by
  exact SparseClades.uncorrelated_sum_bound w x B hcross hdiag

theorem uncorrelated_average_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (x : ι → Ω → ℝ) (B : ℝ)
    (hm : 0 < (Fintype.card ι : ℝ))
    (hcross : ∀ i j, i ≠ j → weightedMean w (fun ω => x i ω * x j ω) = 0)
    (hdiag : ∀ i, weightedMean w (fun ω => (x i ω) ^ 2) ≤ B ^ 2) :
    weightedMean w (fun ω => ((∑ i, x i ω) / (Fintype.card ι : ℝ)) ^ 2) ≤
      B ^ 2 / (Fintype.card ι : ℝ) := by
  exact SparseClades.uncorrelated_average_bound w x B hm hcross hdiag

theorem simultaneous_budget_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (err : Ω → J → ℝ) (v : J → ℝ) (τ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hτ : 0 ≤ τ)
    (hv : ∀ j, weightedMean w (fun ω => (err ω j) ^ 2) ≤ v j) :
    τ ^ 2 * badMass w err τ ≤ ∑ j, v j := by
  exact SparseClades.simultaneous_budget_bound w err v τ hw hτ hv

end

theorem mean_star {α : Type*} [DecidableEq α] {S : Family α} {Γ : Type*} [Fintype Γ] (L : GeneLaw S Γ)
    (U : Finset α) (a c : α) :
    starDistance U S (population L) a c =
      weightedMean L.w (fun g => treeDistance U (L.trees g) a c) := by
  exact SparseClades.mean_star L U a c

theorem context_card {α : Type*} [DecidableEq α] {U A : Finset α} (hA : A ⊆ U) (c : α) (hc : c ∈ U \ A) :
    (contexts U A c).card = 2 ^ (U.card - A.card - 1) := by
  exact SparseClades.context_card hA c hc

theorem aggregate_bucket {α : Type*} [DecidableEq α] {U A : Finset α} {S : Family α}
    (hs : S ⊆ universeClades U) (p : Table α)
    (a c : α) (hc : c ∉ A) :
    (∑ C ∈ contexts U A c, bucket S p A C a) = pairMass S p a c := by
  exact SparseClades.aggregate_bucket hs p a c hc

theorem aggregate_invariant {α : Type*} [DecidableEq α] {U A : Finset α} {S : Family α}
    (hs : S ⊆ universeClades U) (p : Table α)
    (a b c : α) (hc : c ∉ A) :
    (∑ C ∈ contexts U A c, invariant S p A C a b) =
      (starDistance U S p b c - starDistance U S p a c) / 2 := by
  exact SparseClades.aggregate_invariant hs p a b c hc

theorem residual_lower {α : Type*} [DecidableEq α] {U A : Finset α} {S : Family α}
    (hs : S ⊆ universeClades U) (p : Table α)
    (ha : A ∈ S) (a b c : α) (haa : a ∈ A) (hba : b ∈ A) (hab : a ≠ b) (hc : c ∈ U \ A) :
    ∃ C, Admissible U A C a b ∧ c ∈ C ∧
      (starDistance U S p b c - starDistance U S p a c) / 2 /
        (2 : ℝ) ^ (U.card - A.card - 1) ≤ invariant S p A C a b := by
  exact SparseClades.residual_lower hs p ha a b c haa hba hab hc

theorem crossing_triple {α : Type*} [DecidableEq α] {U A : Finset α} {S H : Family α}
    (hs : S ⊆ universeClades U) (ht : MaximalTree S H)
    (ha : A ∈ S) (hn : A ∉ H) :
    ∃ B ∈ H, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ U \ A,
      a ∈ B ∧ c ∈ B ∧ b ∉ B ∧ a ≠ b ∧ a ≠ c := by
  exact SparseClades.crossing_triple hs ht ha hn

theorem star_separation {α : Type*} [DecidableEq α] {U A : Finset α} {S H : Family α} {p : Table α}
    (hs : S ⊆ universeClades U) (ht : MaximalTree S H)
    (fit : StarFit U S H p) (ha : A ∈ S) (hn : A ∉ H) :
    ∃ C a b c, Admissible U A C a b ∧ c ∈ C ∧
      0 < (starDistance U S p b c - starDistance U S p a c) / 2 /
        (2 : ℝ) ^ (U.card - A.card - 1) ∧
      (starDistance U S p b c - starDistance U S p a c) / 2 /
        (2 : ℝ) ^ (U.card - A.card - 1) ≤ invariant S p A C a b := by
  exact SparseClades.star_separation hs ht fit ha hn

theorem star_characterization {α : Type*} [DecidableEq α] {U A : Finset α} {S H : Family α} {p : Table α}
    (h : StarModel U S H p) (ha : A ∈ S) :
    Pass U S p A 0 ↔ A ∈ H := by
  exact SparseClades.star_characterization h ha

theorem star_signal {α : Type*} [DecidableEq α] {U : Finset α} {S H : Family α} {p : Table α}
    (h : StarModel U S H p) : Signal U S H p 0 := by
  exact SparseClades.star_signal h

theorem tree_pair_gap {α : Type*} [DecidableEq α] (U : Finset α) (T : Family α) (tree : Laminar T)
    (a b c : α) (h : ∃ B ∈ T, a ∈ B ∧ c ∈ B ∧ b ∉ B) :
    2 ≤ treeDistance U T b c - treeDistance U T a c := by
  exact SparseClades.tree_pair_gap U T tree a b c h

theorem early_margin {α : Type*} [DecidableEq α] {S : Family α} {Γ : Type*} [Fintype Γ] (L : GeneLaw S Γ)
    (U : Finset α) (a b c : α) (E : Finset Γ)
    (σ : Equiv.Perm Γ) (stable : ∀ i, i ∈ E ↔ σ i ∈ E)
    (early : ∀ i ∈ E, Laminar (L.trees i) ∧ ∃ B ∈ L.trees i, a ∈ B ∧ c ∈ B ∧ b ∉ B)
    (late : ∀ i, i ∉ E → L.w (σ i) = L.w i ∧
      treeDistance U (L.trees (σ i)) b c = treeDistance U (L.trees i) a c ∧
      treeDistance U (L.trees (σ i)) a c = treeDistance U (L.trees i) b c) :
    2 * ∑ i ∈ E, L.w i ≤
      starDistance U S (population L) b c - starDistance U S (population L) a c := by
  exact SparseClades.early_margin L U a b c E σ stable early late

theorem branch_signal {α : Type*} [DecidableEq α] {U : Finset α} {S H : Family α} {p : Table α} (η r : ℝ)
    (hr : 0 ≤ r) (obs : r < η ^ (U.card - 2))
    (tol : 2 * r * 2 ^ (U.card - 3) < η)
    (hs : S ⊆ universeClades U) (ht : MaximalTree S H)
    (trueprob : ∀ A ∈ H, η ^ (U.card - 2) ≤ p A)
    (safe : ∀ A ∈ S, A ∉ H → p A ≤ (1 : ℝ)/3)
    (zero : ∀ A ∈ H, ∀ C a b, Admissible U A C a b → invariant S p A C a b = 0)
    (distance : ∀ B ∈ H, ∀ a ∈ B, ∀ c ∈ B, a ≠ c → ∀ b ∈ U, b ∉ B →
      2 * η ≤ starDistance U S p b c - starDistance U S p a c) :
    Signal U S H p r := by
  exact SparseClades.branch_signal η r hr obs tol hs ht trueprob safe zero distance

theorem uniform_consistency {α : Type*} [DecidableEq α] (U : Finset α) (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε)
    (τ : ℕ → ℝ) (ht : Schedule τ) :
    ∀ᶠ m in atTop, ∀ (Γ : Type*) [Fintype Γ] (S H : Family α) (L : GeneLaw S Γ) (G : Rule α Γ),
      S ⊆ universeClades U → MaximalTree S H →
      meanSize L ≤ ((U.card - 2 : ℕ) : ℝ) →
      (∀ A ∈ H, η ^ (U.card - 2) ≤ population L A) →
      (∀ A ∈ S, A ∉ H → population L A ≤ (1 : ℝ)/3) →
      (∀ A ∈ H, ∀ C a b, Admissible U A C a b → invariant S (population L) A C a b = 0) →
      (∀ B ∈ H, ∀ a ∈ B, ∀ c ∈ B, a ≠ c → ∀ b ∈ U, b ∉ B →
       2 * η ≤ starDistance U S (population L) b c - starDistance U S (population L) a c) →
      rate U H L G τ hybridError m < ε := by
  exact SparseClades.uniform_consistency U η ε hη hε τ ht

theorem uniform_bound {α : Type*} [DecidableEq α] {U : Finset α} {S H : Family α} {Γ : Type*} [Fintype Γ]
    {L : GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ}
    (m : ℕ) (hm : 0 < m) (ht : 0 < τ m) (hs : Signal U S H (population L) (τ m))
    (sub : S ⊆ universeClades U) (mt : meanSize L ≤ ((U.card - 2 : ℕ) : ℝ)) :
    rate U H L G τ hybridError m ≤
      2 ^ U.card * ((U.card - 2 : ℕ) : ℝ) / ((m : ℝ) * (τ m)^2) := by
  exact SparseClades.uniform_bound m hm ht hs sub mt

theorem scan_greedy {α : Type*} [DecidableEq α] (q : Table α) (t : List (Finset α))
    (hs : t.Pairwise (fun A B => q B ≤ q A)) :
    Greedy t.toFinset q (scan t ∅) := by
  exact SparseClades.scan_greedy q t hs

theorem anomaly_failure {α : Type*} {S H G : Family α} {p : Table α} (h : Anomaly S H p 0)
    (g : Greedy S p G) : G ≠ H := by
  exact SparseClades.anomaly_failure h g

theorem protected_exact {α : Type*} [DecidableEq α] {S H G : Family α} {p : Table α} (sub : H ⊆ S)
    (tree : Laminar H)
    (h : Protected S H p 0) (g : Greedy S p G) : G = H := by
  exact SparseClades.protected_exact sub tree h g

theorem side_stable {α : Type*} [DecidableEq α] {S H G : Family α} {p q : Table α} {τ : ℝ} {z : Bool}
    (h : Side S H p z τ)
    (err : ∀ A ∈ S, |q A - p A| ≤ τ) (sub : H ⊆ S) (tree : Laminar H)
    (g : Greedy S q G) : decide (G ≠ H) = z := by
  exact SparseClades.side_stable h err sub tree g

theorem l1_coordinate {α : Type*} (S : Family α) (p q : Table α) (A : Finset α) (ha : A ∈ S) :
    |q A - p A| ≤ l1Error S q p := by
  exact SparseClades.l1_coordinate S p q A ha

theorem hybrid_recovery {α : Type*} [DecidableEq α] {U : Finset α} {S H : Family α} {p q : Table α}
    {τ : ℝ} (hs : Signal U S H p τ) (herr : l1Error S q p ≤ τ) :
    hybrid U S q τ = H := by
  exact SparseClades.hybrid_recovery hs herr

theorem joint_recovery {α : Type*} [DecidableEq α] {U : Finset α} {S H G : Family α} {p q : Table α}
    {τ : ℝ} {z : Bool} (hs : Signal U S H p τ)
    (hz : Side S H p z τ) (herr : l1Error S q p ≤ τ) (hg : Greedy S q G) :
    hybrid U S q τ = H ∧ decide (G ≠ H) = z := by
  exact SparseClades.joint_recovery hs hz herr hg

theorem signal_eventually {α : Type*} [DecidableEq α] {U : Finset α} {S H : Family α} {p : Table α}
    (one : Signal U S H p 0)
    (τ : ℕ → ℝ) (decay : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ m in atTop, Signal U S H p (τ m) := by
  exact SparseClades.signal_eventually one τ decay

theorem untied_regular {α : Type*} [DecidableEq α] {U : Finset α} {S H : Family α} {p : Table α}
    (one : Signal U S H p 0)
    (hne : ∀ A ∈ S, A ∉ H → ∀ B ∈ H, ¬Compatible A B → p A ≠ p B) :
    Regular U S H p := by
  exact SparseClades.untied_regular one hne

theorem regular_eventually {α : Type*} [DecidableEq α] {U : Finset α} {S H : Family α} {p : Table α}
    (h : Regular U S H p)
    (τ : ℕ → ℝ) (decay : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ m in atTop, Signal U S H p (τ m) ∧ Side S H p (zone S H p) (τ m) := by
  exact SparseClades.regular_eventually h τ decay

theorem sample_nonneg {α Γ : Type*} [Fintype Γ] {S : Family α} {m : ℕ} (L : GeneLaw S Γ)
    (ω : Profile m Γ) : 0 ≤ sampleWeight L ω := by
  exact SparseClades.sample_nonneg L ω

theorem sample_unit {α Γ : Type*} [Fintype Γ] {S : Family α} (L : GeneLaw S Γ) (m : ℕ) :
    ∑ ω : Profile m Γ, sampleWeight L ω = 1 := by
  exact SparseClades.sample_unit L m

theorem independent_product {α Γ : Type*} [Fintype Γ] {S : Family α} {m : ℕ} (L : GeneLaw S Γ)
    (f : Fin m → Γ → ℝ) :
    weightedMean (fun ω : Profile m Γ => sampleWeight L ω) (fun ω => ∏ i, f i (ω i)) =
    ∏ i, weightedMean L.w (f i) := by
  exact SparseClades.independent_product L f

theorem centered_cross {α Γ : Type*} [Fintype Γ] {S : Family α} {m : ℕ} (L : GeneLaw S Γ) (f : Γ → ℝ)
    (h : weightedMean L.w f = 0)
    (i j : Fin m) (hne : i ≠ j) :
    weightedMean (fun ω : Profile m Γ => sampleWeight L ω)
      (fun ω => f (ω i) * f (ω j)) = 0 := by
  exact SparseClades.centered_cross L f h i j hne

theorem total_frequency {α Γ : Type*} [Fintype Γ] {S : Family α} [DecidableEq α]
    (L : GeneLaw S Γ) : ∑ A ∈ S, population L A = meanSize L := by
  exact SparseClades.total_frequency L

theorem frequency_variance {α Γ : Type*} [Fintype Γ] {S : Family α} [DecidableEq α] (L : GeneLaw S Γ)
    (A : Finset α) (m : ℕ) (hm : 0 < m) :
    weightedMean (fun ω : Profile m Γ => sampleWeight L ω)
      (fun ω => (observed L ω A - population L A)^2) =
        population L A * (1 - population L A) / m := by
  exact SparseClades.frequency_variance L A m hm

theorem table_second_moment {α Γ : Type*} [Fintype Γ] {S : Family α} [DecidableEq α] (L : GeneLaw S Γ)
    (m : ℕ) (hm : 0 < m) :
    weightedMean (fun ω : Profile m Γ => sampleWeight L ω)
      (fun ω => (l1Error S (observed L ω) (population L))^2) ≤
      S.card * (meanSize L / m) := by
  exact SparseClades.table_second_moment L m hm

theorem rate_range {α Γ : Type*} [DecidableEq α] [Fintype Γ] {S : Family α} (U : Finset α) (H : Family α)
    (L : GeneLaw S Γ) (G : Rule α Γ)
    (τ : ℕ → ℝ) (f : Test) (m : ℕ) :
    0 ≤ rate U H L G τ f m ∧ rate U H L G τ f m ≤ 1 := by
  exact SparseClades.rate_range U H L G τ f m

theorem finite_hybrid {α Γ : Type*} [DecidableEq α] [Fintype Γ] {U : Finset α} {S H : Family α}
    {L : GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (m : ℕ) (hm : 0 < m) (ht : 0 < τ m)
    (hs : Signal U S H (population L) (τ m)) (f : Test) (hf : ∀ y, f false y = false) :
    rate U H L G τ f m ≤ S.card * meanSize L / ((m : ℝ) * (τ m)^2) := by
  exact SparseClades.finite_hybrid m hm ht hs f hf

theorem finite_comparison {α Γ : Type*} [DecidableEq α] [Fintype Γ] {U : Finset α} {S H : Family α}
    {L : GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (m : ℕ) (hm : 0 < m) (f : Test) (z : Bool)
    (ht : 0 < τ m) (hs : Signal U S H (population L) (τ m))
    (hz : Side S H (population L) z (τ m)) (hg : Valid L G) :
    |rate U H L G τ f m - testValue f false z| ≤
      S.card * meanSize L / ((m : ℝ) * (τ m)^2) := by
  exact SparseClades.finite_comparison m hm f z ht hs hz hg

theorem independent_limit {α Γ : Type*} [DecidableEq α] [Fintype Γ] {U : Finset α} {S H : Family α}
    {L : GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (f : Test) (hf : ∀ y, f false y = false)
    (h : Signal U S H (population L) 0) (ht : Schedule τ) :
    Tendsto (rate U H L G τ f) atTop (𝓝 0) := by
  exact SparseClades.independent_limit f hf h ht

theorem star_consistency {α Γ : Type*} [DecidableEq α] [Fintype Γ] {U : Finset α} {S H : Family α}
    {L : GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (h : StarModel U S H (population L)) (ht : Schedule τ) :
    Tendsto (rate U H L G τ hybridError) atTop (𝓝 0) := by
  exact SparseClades.star_consistency h ht

theorem comparison_limit {α Γ : Type*} [DecidableEq α] [Fintype Γ] {U : Finset α} {S H : Family α}
    {L : GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (f : Test) (h : Regular U S H (population L))
    (ht : Schedule τ)
    (hg : Valid L G) :
    Tendsto (rate U H L G τ f) atTop
      (𝓝 (testValue f false (zone S H (population L)))) := by
  exact SparseClades.comparison_limit f h ht hg

theorem average_range {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (f : Test) (m : ℕ) :
    0 ≤ averageRate ν U T Q G τ f m ∧ averageRate ν U T Q G τ f m ≤ 1 := by
  exact SparseClades.average_range f m

theorem mixture_consistency {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (f : Test)
    (hf : ∀ y, f false y = false) (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Signal U S (T t) (population (Q t)) 0)
    (meas : ∀ m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    Tendsto (averageRate ν U T Q G τ f) atTop (𝓝 0) := by
  exact SparseClades.mixture_consistency f hf ht h meas

theorem star_average {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, StarModel U S (T t) (population (Q t)))
    (meas : ∀ m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ hybridError m) ν) :
    Tendsto (averageRate ν U T Q G τ hybridError) atTop (𝓝 0) := by
  exact SparseClades.star_average ht h meas

theorem anomaly_floor {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (f : Test)
    (hf : f false true = true) (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Signal U S (T t) (population (Q t)) 0 ∧ Valid (Q t) G)
    (hz : MeasurableSet {t | zone S (T t) (population (Q t)) = true})
    (meas : ∀ m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    zoneMass ν T Q ≤ liminf (averageRate ν U T Q G τ f) atTop := by
  exact SparseClades.anomaly_floor f hf ht h hz meas

theorem mixture_gain {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Signal U S (T t) (population (Q t)) 0 ∧ Valid (Q t) G)
    (hz : MeasurableSet {t | zone S (T t) (population (Q t)) = true})
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (r : ℝ) (hr : r < zoneMass ν T Q) :
    ∀ᶠ m in atTop, averageRate ν U T Q G τ hybridError m + r <
      averageRate ν U T Q G τ greedyError m ∧ r < averageRate ν U T Q G τ win m := by
  exact SparseClades.mixture_gain ht h hz meas r hr

theorem mixture_improvement {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Signal U S (T t) (population (Q t)) 0 ∧ Valid (Q t) G)
    (hz : MeasurableSet {t | zone S (T t) (population (Q t)) = true})
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (positive : 0 < zoneMass ν T Q) :
    (∀ᶠ m in atTop, averageRate ν U T Q G τ hybridError m <
      averageRate ν U T Q G τ greedyError m) ∧
    Tendsto (fun m => averageRate ν U T Q G τ win m /
      (averageRate ν U T Q G τ win m + averageRate ν U T Q G τ loss m)) atTop (𝓝 1) ∧
    (1/2 < zoneMass ν T Q → ∀ᶠ m in atTop, 1/2 < averageRate ν U T Q G τ win m) := by
  exact SparseClades.mixture_improvement ht h hz meas positive

theorem integrated_limit {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (f : Test) (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Regular U S (T t) (population (Q t)) ∧ Valid (Q t) G)
    (meas : ∀ m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    Tendsto (averageRate ν U T Q G τ f) atTop
      (𝓝 (∫ t, testValue f false (zone S (T t) (population (Q t))) ∂ν)) := by
  exact SparseClades.integrated_limit f ht h meas

theorem predictive_comparison {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Regular U S (T t) (population (Q t)) ∧ Valid (Q t) G)
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    Tendsto (averageRate ν U T Q G τ hybridError) atTop (𝓝 0) ∧
    Tendsto (averageRate ν U T Q G τ greedyError) atTop (𝓝 (zoneMass ν T Q)) ∧
    Tendsto (averageRate ν U T Q G τ win) atTop (𝓝 (zoneMass ν T Q)) ∧
    Tendsto (averageRate ν U T Q G τ loss) atTop (𝓝 0) := by
  exact SparseClades.predictive_comparison ht h meas

theorem strict_improvement {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Regular U S (T t) (population (Q t)) ∧ Valid (Q t) G)
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (positive : 0 < zoneMass ν T Q) :
    (∀ᶠ m in atTop, averageRate ν U T Q G τ hybridError m <
      averageRate ν U T Q G τ greedyError m) ∧
    Tendsto (fun m => averageRate ν U T Q G τ win m /
      (averageRate ν U T Q G τ win m + averageRate ν U T Q G τ loss m)) atTop (𝓝 1) := by
  exact SparseClades.strict_improvement ht h meas positive

theorem majority_criterion {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Regular U S (T t) (population (Q t)) ∧ Valid (Q t) G)
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    (1/2 < zoneMass ν T Q → ∀ᶠ m in atTop, 1/2 < averageRate ν U T Q G τ win m) ∧
    (zoneMass ν T Q < 1/2 → ∀ᶠ m in atTop, averageRate ν U T Q G τ greedyError m < 1/2) := by
  exact SparseClades.majority_criterion ht h meas

theorem rational_schedule : Schedule cutoff := by
  exact SparseClades.rational_schedule

theorem quartet_gap (x y : ℝ) (hx : 1/2 ≤ x) (hy : 49/50 ≤ y) (hi : y ≤ 1) :
    13/1800 ≤ cdProb x y - abcProb x y := by
  exact SparseClades.quartet_gap x y hx hy hi

theorem only_conflict {α : Type*} [DecidableEq α] (X B : Finset α) (c d : α) (hcX : c ∉ X)
    (hdX : d ∉ insert c X)
    (hx : Compatible X B) (ht : Compatible (insert c X) B)
    (hq : Compatible (insert d (insert c X)) B) (conf : ¬Compatible {c,d} B) :
    B = insert c X := by
  exact SparseClades.only_conflict X B c d hcX hdX hx ht hq conf

theorem embedded_anomaly {α : Type*} [DecidableEq α] {S H : Family α} {p : Table α}
    (h : Caterpillar S H p) :
    Anomaly S H p (1/2000) ∧ zone S H p = true := by
  exact SparseClades.embedded_anomaly h

theorem zone_lower_bound {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} (E : Set Θ) (hE : MeasurableSet E)
    (inc : ∀ t ∈ E, Caterpillar S (T t) (population (Q t)))
    (hi : Integrable (fun t => if zone S (T t) (population (Q t)) then (1 : ℝ) else 0) ν) :
    ν.real E ≤ zoneMass ν T Q := by
  exact SparseClades.zone_lower_bound E hE inc hi

theorem average_bound {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (m : ℕ) (hm : 0 < m)
    (ht : 0 < τ m) (f : Test)
    (D : ℝ) (hD : 0 ≤ D) (E : Set Θ) (hE : MeasurableSet E)
    (hg : ∀ t ∈ E, Signal U S (T t) (population (Q t)) (τ m) ∧
      Side S (T t) (population (Q t)) (zone S (T t) (population (Q t))) (τ m) ∧
      Valid (Q t) G ∧ meanSize (Q t) ≤ D)
    (ha : Integrable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (hb : Integrable (fun t => testValue f false (zone S (T t) (population (Q t)))) ν) :
    |averageRate ν U T Q G τ f m -
        ∫ t, testValue f false (zone S (T t) (population (Q t))) ∂ν| ≤
      ν.real Eᶜ + S.card * D / ((m:ℝ) * (τ m)^2) := by
  exact SparseClades.average_bound m hm ht f D hD E hE hg ha hb

theorem finite_improvement {α Γ Θ : Type*} [DecidableEq α] [Fintype Γ] [MeasurableSpace Θ]
    {U : Finset α} {S : Family α} {ν : Measure Θ} [IsProbabilityMeasure ν]
    {T : Θ → Family α} {Q : Θ → GeneLaw S Γ} {G : Rule α Γ} {τ : ℕ → ℝ} (m : ℕ) (hm : 0 < m)
    (ht : 0 < τ m)
    (D : ℝ) (hD : 0 ≤ D) (E : Set Θ) (hE : MeasurableSet E)
    (hg : ∀ t ∈ E, Signal U S (T t) (population (Q t)) (τ m) ∧
      Side S (T t) (population (Q t)) (zone S (T t) (population (Q t))) (τ m) ∧
      Valid (Q t) G ∧ meanSize (Q t) ≤ D)
    (ha : ∀ f, Integrable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (hb : Integrable (fun t => if zone S (T t) (population (Q t)) then (1:ℝ) else 0) ν)
    (gap : 2 * (ν.real Eᶜ + S.card * D / ((m:ℝ) * (τ m)^2)) < zoneMass ν T Q) :
    averageRate ν U T Q G τ hybridError m < averageRate ν U T Q G τ greedyError m := by
  exact SparseClades.finite_improvement m hm ht D hD E hE hg ha hb gap

end SparseCladesChallenge
