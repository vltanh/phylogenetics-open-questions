import SparseClades.Main

namespace SparseCladesChallenge

open Finset

variable {α : Type*} [DecidableEq α]

def Compatible (A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def Laminar (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, Compatible A B

/-- A rooted hierarchy recorded by its nontrivial clades. Multifurcations are allowed. -/
structure CladeTree (U : Finset α) where
  clades : Finset (Finset α)
  nontrivial : ∀ A ∈ clades, A ⊆ U ∧ 2 ≤ A.card ∧ A.card < U.card
  compatible : Laminar clades

def universeClades (U : Finset α) : Finset (Finset α) :=
  U.powerset.filter (fun A => 2 ≤ A.card ∧ A.card < U.card)

def Admissible (U A C : Finset α) (a b : α) : Prop :=
  A ⊆ U ∧ 2 ≤ A.card ∧ A.card < U.card ∧
  C ⊆ U \ A ∧ C.Nonempty ∧ a ∈ A ∧ b ∈ A ∧ a ≠ b

def coefficient (A C : Finset α) (a b : α) (D : Finset α) : ℝ :=
  if D \ A = C then
    (if a ∈ D then 1 else 0) - (if b ∈ D then 1 else 0)
  else 0

def invariant (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a b : α) : ℝ :=
  ∑ D ∈ S, p D * coefficient A C a b D

def bucket (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a : α) : ℝ :=
  ∑ D ∈ S, if D \ A = C ∧ a ∈ D then p D else 0

def outsideBuckets (S : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  (S.image (fun D => D \ A)).erase ∅

def Pass (U : Finset α) (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A : Finset α) (τ : ℝ) : Prop :=
  ∀ C a b, Admissible U A C a b → |invariant S p A C a b| ≤ τ

def SparsePass (U : Finset α) (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A : Finset α) (τ : ℝ) : Prop :=
  ∀ C ∈ outsideBuckets S A, ∀ a b,
    Admissible U A C a b → |bucket S p A C a - bucket S p A C b| ≤ τ

def empirical {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (trees : ι → Finset (Finset α)) (D : Finset α) : ℝ :=
  ∑ i, w i * (if D ∈ trees i then 1 else 0)

def treeScore (H : Finset (Finset α)) (A C : Finset α) (a b : α) : ℝ :=
  ∑ D ∈ H, coefficient A C a b D

noncomputable def candidates (S : Finset (Finset α)) (q : Finset α → ℝ) :=
  S.filter (fun A => 0 < q A)

noncomputable def anchors (K : Finset (Finset α)) (q : Finset α → ℝ) (τ : ℝ) :=
  K.filter (fun A => (1 : ℝ) / 3 + τ < q A)

noncomputable def lowAccepted (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) := by
  classical
  exact K.filter (fun A => A ∉ anchors K q τ ∧ Pass U S q A τ ∧
    ∀ B ∈ anchors K q τ, Compatible A B)

noncomputable def preliminary (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) :=
  anchors K q τ ∪ lowAccepted U S K q τ

noncomputable def conflictFilter (R : Finset (Finset α)) := by
  classical
  exact R.filter (fun A => ∀ B ∈ R, Compatible A B)

noncomputable def hybrid (U : Finset α) (S : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) :=
  conflictFilter (preliminary U S (candidates S q) q τ)

def l1Error (S : Finset (Finset α)) (p q : Finset α → ℝ) : ℝ :=
  ∑ D ∈ S, |p D - q D|

/-- Number of bucket-coordinate additions, excluding set and dictionary operations. -/
def coordinateUpdates (K : Finset (Finset α)) : ℕ :=
  ∑ A ∈ K, ∑ D ∈ K, (D ∩ A).card

def weightedMean {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * f ω

noncomputable def badMass {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (err : Ω → J → ℝ) (τ : ℝ) : ℝ := by
  classical
  exact ∑ ω, if ∃ j, τ < |err ω j| then w ω else 0

theorem source_term_iff (A C D : Finset α) (a b : α)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hCA : Disjoint C A) :
    (D \ A = C ∧ a ∈ D ∧ b ∉ D) ↔
      ∃ E ⊆ A \ {a, b}, D = E ∪ {a} ∪ C := by
  exact SparseClades.source_term_iff A C D a b ha hb hab hCA

theorem coefficient_abs_le_one (A C D : Finset α) (a b : α) :
    |coefficient A C a b D| ≤ 1 := by
  exact SparseClades.coefficient_abs_le_one A C D a b

theorem grouped_identity (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a b : α) :
    invariant S p A C a b = bucket S p A C a - bucket S p A C b := by
  exact SparseClades.grouped_identity S p A C a b

theorem support_reduction (S K : Finset (Finset α)) (p : Finset α → ℝ)
    (hKS : K ⊆ S) (hp : ∀ D ∈ S, D ∉ K → p D = 0)
    (A C : Finset α) (a b : α) :
    invariant S p A C a b = invariant K p A C a b := by
  exact SparseClades.support_reduction S K p hKS hp A C a b

theorem missing_bucket_zero (S : Finset (Finset α)) (p : Finset α → ℝ)
    (A C : Finset α) (a b : α) (hC : C.Nonempty)
    (hmiss : C ∉ outsideBuckets S A) : invariant S p A C a b = 0 := by
  exact SparseClades.missing_bucket_zero S p A C a b hC hmiss

theorem pass_iff_sparse (U : Finset α) (S : Finset (Finset α))
    (p : Finset α → ℝ) (A : Finset α) (τ : ℝ) (hτ : 0 ≤ τ) :
    Pass U S p A τ ↔ SparsePass U S p A τ := by
  exact SparseClades.pass_iff_sparse U S p A τ hτ

theorem invariant_sub (S : Finset (Finset α)) (p q : Finset α → ℝ)
    (A C : Finset α) (a b : α) :
    invariant S p A C a b - invariant S q A C a b =
      invariant S (fun D => p D - q D) A C a b := by
  exact SparseClades.invariant_sub S p q A C a b

theorem invariant_error_bound (S : Finset (Finset α)) (p q : Finset α → ℝ)
    (A C : Finset α) (a b : α) :
    |invariant S p A C a b - invariant S q A C a b| ≤ l1Error S p q := by
  exact SparseClades.invariant_error_bound S p q A C a b

theorem bucket_count_bound (S : Finset (Finset α)) (A : Finset α) :
    (outsideBuckets S A).card ≤ S.card := by
  exact SparseClades.bucket_count_bound S A

theorem coordinate_update_bound (U : Finset α) (K : Finset (Finset α))
    (hK : ∀ D ∈ K, D ⊆ U) :
    coordinateUpdates K ≤ K.card * K.card * U.card := by
  exact SparseClades.coordinate_update_bound U K hK

theorem empirical_score {ι : Type*} [Fintype ι] (S : Finset (Finset α))
    (w : ι → ℝ) (trees : ι → Finset (Finset α))
    (hS : ∀ i, trees i ⊆ S) (A C : Finset α) (a b : α) :
    invariant S (empirical w trees) A C a b =
      ∑ i, w i * treeScore (trees i) A C a b := by
  exact SparseClades.empirical_score S w trees hS A C a b

theorem tree_score_bound (H : Finset (Finset α)) (A C : Finset α) (a b : α) :
    |treeScore H A C a b| ≤ (H.card : ℝ) := by
  exact SparseClades.tree_score_bound H A C a b

theorem range_bound_iff (A : Finset α) (z : α → ℝ) (lo hi : α) (τ : ℝ)
    (hlo : lo ∈ A) (hhi : hi ∈ A)
    (hmin : ∀ a ∈ A, z lo ≤ z a) (hmax : ∀ a ∈ A, z a ≤ z hi) :
    (∀ a ∈ A, ∀ b ∈ A, |z a - z b| ≤ τ) ↔ z hi - z lo ≤ τ := by
  exact SparseClades.range_bound_iff A z lo hi τ hlo hhi hmin hmax

theorem sharp_single_clade (t : ℝ) :
    invariant ({({0, 2} : Finset ℕ)} : Finset (Finset ℕ)) (fun _ => t)
      {0, 1} {2} 0 1 = t := by
  exact SparseClades.sharp_single_clade t

theorem profile_support_bound {ι : Type*} [Fintype ι]
    (trees : ι → Finset (Finset α)) (B : ℕ)
    (hB : ∀ i, (trees i).card ≤ B) :
    (Finset.univ.biUnion trees).card ≤ Fintype.card ι * B := by
  exact SparseClades.profile_support_bound trees B hB

theorem compatible_symm (A B : Finset α) (h : Compatible A B) : Compatible B A := by
  exact SparseClades.compatible_symm A B h

theorem conflict_filter_laminar (R : Finset (Finset α)) : Laminar (conflictFilter R) := by
  exact SparseClades.conflict_filter_laminar R

theorem conflict_filter_eq (R : Finset (Finset α)) (hR : Laminar R) :
    conflictFilter R = R := by
  exact SparseClades.conflict_filter_eq R hR

theorem hybrid_laminar (U : Finset α) (S : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ) : Laminar (hybrid U S q τ) := by
  exact SparseClades.hybrid_laminar U S q τ

theorem anchors_retained (U : Finset α) (S K : Finset (Finset α))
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

theorem preliminary_exact (U : Finset α) (S H : Finset (Finset α))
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

theorem hybrid_exact (U : Finset α) (S H : Finset (Finset α))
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

theorem pass_support_iff (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (A : Finset α) (τ : ℝ)
    (hKS : K ⊆ S) (hzero : ∀ D ∈ S, D ∉ K → q D = 0) :
    Pass U S q A τ ↔ Pass U K q A τ := by
  exact SparseClades.pass_support_iff U S K q A τ hKS hzero

theorem hybrid_support_eq (U : Finset α) (S K : Finset (Finset α))
    (q : Finset α → ℝ) (τ : ℝ)
    (hKS : K ⊆ S) (hzero : ∀ D ∈ S, D ∉ K → q D = 0)
    (hpos : ∀ D ∈ K, 0 < q D) :
    hybrid U S q τ = hybrid U K q τ := by
  exact SparseClades.hybrid_support_eq U S K q τ hKS hzero hpos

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

end SparseCladesChallenge
