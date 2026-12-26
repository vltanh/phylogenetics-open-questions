import Mathlib

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace LinkedTerracesChallenge

def Positive {E : Type*} (x : E → ℝ) : Prop := ∀ e, 0 < x e
def Nonnegative {E : Type*} (x : E → ℝ) : Prop := ∀ e, 0 ≤ x e

def Binary {R E : Type*} (A : Matrix R E ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

def NonnegativeMatrix {R E : Type*} (A : Matrix R E ℝ) : Prop := ∀ i j, 0 ≤ A i j

def PositiveImage {R E : Type*} [Fintype E] (A : Matrix R E ℝ) : Set (R → ℝ) :=
  {t | ∃ x, Positive x ∧ A.mulVec x = t}

def ColumnCone {R E : Type*} [Fintype E] (A : Matrix R E ℝ) : Set (R → ℝ) :=
  {t | ∃ x, Nonnegative x ∧ A.mulVec x = t}

def ConeCertificate {R E F : Type*} [Fintype E] [Fintype F]
    (A : Matrix R E ℝ) (B : Matrix R F ℝ) : Prop :=
  ∃ C : Matrix F E ℝ, ∃ D : Matrix E F ℝ,
    NonnegativeMatrix C ∧ NonnegativeMatrix D ∧ A = B * C ∧ B = A * D

def smallStep {E : Type*} [Fintype E] (x r : E → ℝ) : ℝ :=
  1 / (1 + ∑ e, r e / x e)

def zeroInvisible {R E : Type*} [Fintype R] (B : Matrix R E ℝ) (y : E → ℝ) : E → ℝ := by
  classical
  exact fun j => if ∃ i, B i j = 1 then y j else 0

def rowSupport {R E : Type*} [Fintype E] (A : Matrix R E ℝ) (i : R) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => A i e = 1)

def columnSupport {R E : Type*} [Fintype R] (A : Matrix R E ℝ) (e : E) : Finset R := by
  classical
  exact Finset.univ.filter (fun i => A i e = 1)

def NestedColumns {R E : Type*} [Fintype R] (A : Matrix R E ℝ) : Prop :=
  ∀ e f, columnSupport A e ⊆ columnSupport A f ∨ columnSupport A f ⊆ columnSupport A e

def principalUpper {R E : Type*} [Fintype R] [Fintype E]
    (A : Matrix R E ℝ) (i : R) : Finset R := by
  classical
  exact Finset.univ.filter (fun j => rowSupport A i ⊆ rowSupport A j)

def mscProbability (σ : Fin 3) (t : ℝ) (k : Fin 3) : ℝ :=
  if k = σ then 1 - 2 * Real.exp (-t) / 3 else Real.exp (-t) / 3

def lawVector {R : Type*} (σ : R → Fin 3) (t : R → ℝ) : R → Fin 3 → ℝ :=
  fun i k => mscProbability (σ i) (t i) k

def ProbabilityFamily {R E : Type*} [Fintype E]
    (σ : R → Fin 3) (A : Matrix R E ℝ) : Set (R → Fin 3 → ℝ) :=
  lawVector σ '' PositiveImage A

def likelihood {R : Type*} [Fintype R] (n : R → Fin 3 → ℕ) (p : R → Fin 3 → ℝ) : ℝ :=
  ∏ i, ∏ k, (p i k)^(n i k)

def profile {R E : Type*} [Fintype R] [Fintype E]
    (n : R → Fin 3 → ℕ) (σ : R → Fin 3) (A : Matrix R E ℝ) : ℝ :=
  sSup (likelihood n '' ProbabilityFamily σ A)

def balancedFixture : Matrix (Fin 2) (Fin 2) ℝ := fun _ e => if e = 0 then 1 else 0
def orderedFixture : Matrix (Fin 2) (Fin 2) ℝ := fun i e => if e = 0 ∨ i = 1 then 1 else 0
def separationCounts : Fin 2 → Fin 3 → ℕ :=
  fun i k => if i = 0 then (if k = 0 then 0 else 1) else (if k = 0 then 2 else 0)
def orderedLengths : Fin 2 → ℝ := fun _ => Real.log 2

/-- Standard clade representation of a rooted phylogenetic tree, possibly unresolved. -/
structure Hierarchy (α : Type*) [Fintype α] [DecidableEq α] where
  clusters : Finset (Finset α)
  root_mem : Finset.univ ∈ clusters
  singleton_mem : ∀ a, {a} ∈ clusters
  laminar : ∀ C ∈ clusters, ∀ D ∈ clusters,
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

def IsMRCA {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (U C : Finset α) : Prop :=
  C ∈ T.clusters ∧ U ⊆ C ∧ ∀ D ∈ T.clusters, U ⊆ D → C ⊆ D

def mrca {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (U : Finset α) : Finset α := by
  classical
  exact if h : ∃ C, IsMRCA T U C then Classical.choose h else ∅

def InternalEdge {α : Type*} [Fintype α] [DecidableEq α] (T : Hierarchy α) :=
  {C : Finset α // C ∈ T.clusters ∧ 2 ≤ C.card ∧ C ≠ Finset.univ}

instance {α : Type*} [Fintype α] [DecidableEq α] (T : Hierarchy α) :
    Fintype (InternalEdge T) := by unfold InternalEdge; infer_instance

def separates {α : Type*} [DecidableEq α] (C : Finset α) (a b c : α) : Prop :=
  a ∈ C ∧ b ∈ C ∧ c ∉ C

instance {α : Type*} [DecidableEq α] (C : Finset α) (a b c : α) : Decidable (separates C a b c) := by
  unfold separates
  infer_instance

def tripleIncidence {α R : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b c : R → α) : Matrix R (InternalEdge T) ℝ :=
  fun i e => if separates e.val (a i) (b i) (c i) then 1 else 0

/-- The internal induced-triple path is the interval between its two ancestral vertices. -/
def onTriplePath {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b c : α) (e : InternalEdge T) : Prop :=
  mrca T {a, b} ⊆ e.val ∧ e.val ⊂ mrca T {a, b, c}

instance {α : Type*} [Fintype α] [DecidableEq α] (T : Hierarchy α)
    (a b c : α) (e : InternalEdge T) : Decidable (onTriplePath T a b c e) := by
  unfold onTriplePath
  infer_instance

def triplePathLength {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b c : α) (length : InternalEdge T → ℝ) : ℝ :=
  ∑ e, if onTriplePath T a b c e then length e else 0

variable {α R E F : Type*} [Fintype α] [DecidableEq α] [Fintype R] [Fintype E] [Fintype F]

theorem binary_nonnegative {A : Matrix R E ℝ} (hA : Binary A) : NonnegativeMatrix A := by
  sorry

theorem mulVec_nonnegative {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    {x : E → ℝ} (hx : Nonnegative x) : Nonnegative (A.mulVec x) := by
  sorry

theorem small_step_positive {x r : E → ℝ} (hx : Positive x) (hr : Nonnegative r) :
    0 < smallStep x r ∧ ∀ i, smallStep x r * r i < x i := by
  sorry

theorem positive_transport {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    {C : Matrix F E ℝ} {D : Matrix E F ℝ}
    (hC : NonnegativeMatrix C) (hD : NonnegativeMatrix D)
    (hA : A = B * C) (hB : B = A * D)
    {x : E → ℝ} (hx : Positive x) : ∃ y, Positive y ∧ B.mulVec y = A.mulVec x := by
  sorry

theorem certificate_positive_images {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ConeCertificate A B) : PositiveImage A = PositiveImage B := by
  sorry

theorem certificate_cones {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ConeCertificate A B) : ColumnCone A = ColumnCone B := by
  sorry

theorem column_in_cone (A : Matrix R E ℝ) (j : E) :
    (fun i => A i j) ∈ ColumnCone A := by
  sorry

theorem columns_factorization {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ∀ j, (fun i => A i j) ∈ ColumnCone B) :
    ∃ C : Matrix F E ℝ, NonnegativeMatrix C ∧ A = B * C := by
  sorry

theorem cones_certificate {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ColumnCone A = ColumnCone B) : ConeCertificate A B := by
  sorry

theorem cones_iff_certificate (A : Matrix R E ℝ) (B : Matrix R F ℝ) :
    ColumnCone A = ColumnCone B ↔ ConeCertificate A B := by
  sorry

theorem zero_invisible_preserves {B : Matrix R F ℝ} (hB : Binary B) (y : F → ℝ) :
    B.mulVec (zeroInvisible B y) = B.mulVec y := by
  sorry

theorem zero_invisible_bounds {B : Matrix R F ℝ} (hB : Binary B)
    {y : F → ℝ} (hy : Nonnegative y) (j : F) :
    0 ≤ zeroInvisible B y j ∧ zeroInvisible B y j ≤ ∑ i, B.mulVec y i := by
  sorry

theorem continuous_mulVec (A : Matrix R E ℝ) : Continuous A.mulVec := by
  sorry

theorem bounded_observation {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    {x : E → ℝ} (hx : ∀ j, x j ≤ 2) :
    (∑ i, A.mulVec x i) ≤ ∑ i, ∑ j, 2 * A i j := by
  sorry

theorem positive_inclusion_columns {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : NonnegativeMatrix A) (hB : Binary B)
    (hAB : PositiveImage A ⊆ PositiveImage B) (j : E) :
    (fun i => A i j) ∈ ColumnCone B := by
  sorry

theorem positive_images_iff_certificate {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) :
    PositiveImage A = PositiveImage B ↔ ConeCertificate A B := by
  sorry

theorem positive_images_iff_cones {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) :
    PositiveImage A = PositiveImage B ↔ ColumnCone A = ColumnCone B := by
  sorry

theorem exists_mrca (T : Hierarchy α) {U : Finset α} (hU : U.Nonempty) :
    ∃ C, IsMRCA T U C := by
  sorry

theorem mrca_spec (T : Hierarchy α) {U : Finset α} (hU : U.Nonempty) :
    IsMRCA T U (mrca T U) := by
  sorry

theorem mrca_unique (T : Hierarchy α) {U C D : Finset α}
    (hC : IsMRCA T U C) (hD : IsMRCA T U D) : C = D := by
  sorry

theorem separates_iff_path (T : Hierarchy α) (a b c : α) (e : InternalEdge T) :
    separates e.val a b c ↔ onTriplePath T a b c e := by
  sorry

theorem tree_path_incidence (T : Hierarchy α) (a b c : R → α)
    (length : InternalEdge T → ℝ) (i : R) :
    triplePathLength T (a i) (b i) (c i) length =
      (tripleIncidence T a b c).mulVec length i := by
  sorry

theorem tree_incidence_binary (T : Hierarchy α) (a b c : R → α) :
    Binary (tripleIncidence T a b c) := by
  sorry

theorem separating_clade_is_edge (T : Hierarchy α) {a b c : α} (hab : a ≠ b)
    {C : Finset α} (hC : C ∈ T.clusters) (hs : separates C a b c) :
    ∃ e : InternalEdge T, e.val = C := by
  sorry

theorem resolved_row_visible (T : Hierarchy α) (a b c : R → α)
    (hab : ∀ i, a i ≠ b i)
    (hdisplay : ∀ i, ∃ C ∈ T.clusters, separates C (a i) (b i) (c i)) :
    ∀ i, ∃ e, tripleIncidence T a b c i e = 1 := by
  sorry

theorem anchor_pair_clade (T : Hierarchy α) {a b : α}
    (hcover : ∀ c, c ≠ a → c ≠ b →
      ∃ C ∈ T.clusters, separates C a b c) : {a, b} ∈ T.clusters := by
  sorry

theorem anchor_ancestors_chain (T : Hierarchy α) {a : α} {C D : Finset α}
    (hC : C ∈ T.clusters) (hD : D ∈ T.clusters) (haC : a ∈ C) (haD : a ∈ D) :
    C ⊆ D ∨ D ⊆ C := by
  sorry

theorem msc_history_formula (σ : Fin 3) (t : ℝ) (k : Fin 3) :
    mscProbability σ t k =
      (if k = σ then 1 - Real.exp (-t) else 0) + Real.exp (-t) / 3 := by
  sorry

theorem msc_probability_positive {t : ℝ} (ht : 0 ≤ t) (σ k : Fin 3) :
    0 < mscProbability σ t k := by
  sorry

theorem msc_probability_sum (σ : Fin 3) (t : ℝ) :
    ∑ k, mscProbability σ t k = 1 := by
  sorry

theorem msc_probability_le_one {t : ℝ} (ht : 0 ≤ t) (σ k : Fin 3) :
    mscProbability σ t k ≤ 1 := by
  sorry

theorem likelihood_bounds (σ : R → Fin 3) {t : R → ℝ} (ht : Nonnegative t)
    (n : R → Fin 3 → ℕ) :
    0 ≤ likelihood n (lawVector σ t) ∧ likelihood n (lawVector σ t) ≤ 1 := by
  sorry

theorem visible_positive_length {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    (hrow : ∀ i, ∃ j, A i j = 1) {x : E → ℝ} (hx : Positive x) :
    Positive (A.mulVec x) := by
  sorry

theorem positive_image_lengths {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    (hrow : ∀ i, ∃ j, A i j = 1) {t : R → ℝ} (ht : t ∈ PositiveImage A) : Positive t := by
  sorry

theorem msc_concordant_gt {t : ℝ} (ht : 0 < t) (σ : Fin 3) :
    1 / 3 < mscProbability σ t σ := by
  sorry

theorem msc_discordant_lt {t : ℝ} (ht : 0 < t) {σ k : Fin 3} (hk : k ≠ σ) :
    mscProbability σ t k < 1 / 3 := by
  sorry

theorem msc_length_injective (σ : Fin 3) {t s : ℝ}
    (he : mscProbability σ t = mscProbability σ s) : t = s := by
  sorry

theorem msc_law_injective {σ τ : Fin 3} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (he : mscProbability σ t = mscProbability τ s) : σ = τ ∧ t = s := by
  sorry

theorem law_vector_injective (σ : R → Fin 3) : Function.Injective (lawVector σ) := by
  sorry

theorem fixed_labels_family_iff (σ : R → Fin 3) (A : Matrix R E ℝ) (B : Matrix R F ℝ) :
    ProbabilityFamily σ A = ProbabilityFamily σ B ↔ PositiveImage A = PositiveImage B := by
  sorry

theorem equal_families_labels {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : NonnegativeMatrix A) (hB : NonnegativeMatrix B)
    (hrowA : ∀ i, ∃ j, A i j = 1) (hrowB : ∀ i, ∃ j, B i j = 1)
    (he : ProbabilityFamily σ A = ProbabilityFamily τ B) : σ = τ := by
  sorry

theorem probability_families_iff {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B)
    (hrowA : ∀ i, ∃ j, A i j = 1) (hrowB : ∀ i, ∃ j, B i j = 1) :
    ProbabilityFamily σ A = ProbabilityFamily τ B ↔
      σ = τ ∧ ColumnCone A = ColumnCone B := by
  sorry

theorem probability_families_iff_certificate
    {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B)
    (hrowA : ∀ i, ∃ j, A i j = 1) (hrowB : ∀ i, ∃ j, B i j = 1) :
    ProbabilityFamily σ A = ProbabilityFamily τ B ↔ σ = τ ∧ ConeCertificate A B := by
  sorry

theorem likelihood_values_equal {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ProbabilityFamily σ A = ProbabilityFamily τ B) (n : R → Fin 3 → ℕ) :
    likelihood n '' ProbabilityFamily σ A = likelihood n '' ProbabilityFamily τ B := by
  sorry

theorem profiles_equal {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ProbabilityFamily σ A = ProbabilityFamily τ B) (n : R → Fin 3 → ℕ) :
    profile n σ A = profile n τ B := by
  sorry

theorem likelihood_attainment_equal {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ProbabilityFamily σ A = ProbabilityFamily τ B) (n : R → Fin 3 → ℕ) :
    (∃ p ∈ ProbabilityFamily σ A, likelihood n p = profile n σ A) ↔
      ∃ p ∈ ProbabilityFamily τ B, likelihood n p = profile n τ B := by
  sorry

theorem richer_law_families_iff {Ω : Type*} (σ : R → Fin 3)
    (A : Matrix R E ℝ) (B : Matrix R F ℝ)
    (encode : (R → ℝ) → Ω) (marginal : Ω → R → Fin 3 → ℝ)
    (hm : ∀ t ∈ PositiveImage A ∪ PositiveImage B, marginal (encode t) = lawVector σ t) :
    encode '' PositiveImage A = encode '' PositiveImage B ↔ PositiveImage A = PositiveImage B := by
  sorry

theorem mem_row_support (A : Matrix R E ℝ) (i : R) (e : E) :
    e ∈ rowSupport A i ↔ A i e = 1 := by
  sorry

theorem mem_column_support (A : Matrix R E ℝ) (e : E) (i : R) :
    i ∈ columnSupport A e ↔ A i e = 1 := by
  sorry

theorem mem_principal_upper (A : Matrix R E ℝ) (i j : R) :
    j ∈ principalUpper A i ↔ rowSupport A i ⊆ rowSupport A j := by
  sorry

theorem nested_columns_rows_total {A : Matrix R E ℝ} (hA : NestedColumns A) (i j : R) :
    rowSupport A i ⊆ rowSupport A j ∨ rowSupport A j ⊆ rowSupport A i := by
  sorry

theorem column_is_principal {A : Matrix R E ℝ} (hA : NestedColumns A) (e : E)
    (hne : (columnSupport A e).Nonempty) :
    ∃ i, columnSupport A e = principalUpper A i := by
  sorry

theorem principal_is_column {A : Matrix R E ℝ} (hA : NestedColumns A)
    (hrow : ∀ i, ∃ e, A i e = 1) (i : R) :
    ∃ e, columnSupport A e = principalUpper A i := by
  sorry

theorem binary_column_eq_of_support {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) {e : E} {f : F}
    (he : columnSupport A e = columnSupport B f) : (fun i => A i e) = fun i => B i f := by
  sorry

theorem equal_row_order_cones {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1)
    (hord : ∀ i j, rowSupport A i ⊆ rowSupport A j ↔ rowSupport B i ⊆ rowSupport B j) :
    ColumnCone A = ColumnCone B := by
  sorry

theorem row_subset_coordinates {A : Matrix R E ℝ} (hA : Binary A)
    {i j : R} (hij : rowSupport A i ⊆ rowSupport A j)
    {x : E → ℝ} (hx : Nonnegative x) : A.mulVec x i ≤ A.mulVec x j := by
  sorry

theorem row_strict_coordinates {A : Matrix R E ℝ} (hA : Binary A)
    {i j : R} (hij : rowSupport A i ⊂ rowSupport A j)
    {x : E → ℝ} (hx : Positive x) : A.mulVec x i < A.mulVec x j := by
  sorry

theorem nested_coordinate_order {A : Matrix R E ℝ} (hA : Binary A) (hc : NestedColumns A)
    {x : E → ℝ} (hx : Positive x) (i j : R) :
    A.mulVec x i ≤ A.mulVec x j ↔ rowSupport A i ⊆ rowSupport A j := by
  sorry

theorem nested_images_iff_order {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1) :
    PositiveImage A = PositiveImage B ↔
      ∀ i j, rowSupport A i ⊆ rowSupport A j ↔ rowSupport B i ⊆ rowSupport B j := by
  sorry

theorem nested_common_point_equal {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1)
    {t : R → ℝ} (htA : t ∈ PositiveImage A) (htB : t ∈ PositiveImage B) :
    PositiveImage A = PositiveImage B := by
  sorry

theorem nested_images_equal_or_disjoint {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1) :
    PositiveImage A = PositiveImage B ∨ Disjoint (PositiveImage A) (PositiveImage B) := by
  sorry

theorem anchor_incidence_nested {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b : α) (c : R → α) :
    NestedColumns (tripleIncidence T (fun _ => a) (fun _ => b) c) := by
  sorry

theorem anchor_families_iff_order {α : Type*} [Fintype α] [DecidableEq α]
    (T U : Hierarchy α) (a b : α) (c : R → α) (hab : a ≠ b)
    (hT : ∀ i, ∃ C ∈ T.clusters, separates C a b (c i))
    (hU : ∀ i, ∃ C ∈ U.clusters, separates C a b (c i)) :
    ProbabilityFamily (fun _ => 0) (tripleIncidence T (fun _ => a) (fun _ => b) c) =
      ProbabilityFamily (fun _ => 0) (tripleIncidence U (fun _ => a) (fun _ => b) c) ↔
    ∀ i j,
      rowSupport (tripleIncidence T (fun _ => a) (fun _ => b) c) i ⊆
          rowSupport (tripleIncidence T (fun _ => a) (fun _ => b) c) j ↔
      rowSupport (tripleIncidence U (fun _ => a) (fun _ => b) c) i ⊆
          rowSupport (tripleIncidence U (fun _ => a) (fun _ => b) c) j := by
  sorry

theorem two_row_likelihood (t : Fin 2 → ℝ) :
    likelihood separationCounts (lawVector (fun _ => 0) t) =
      (Real.exp (-(t 0)) / 3)^2 * (1 - 2 * Real.exp (-(t 1)) / 3)^2 := by
  sorry

theorem balanced_fixture_coordinates (x : Fin 2 → ℝ) :
    balancedFixture.mulVec x = fun _ => x 0 := by
  sorry

theorem ordered_fixture_coordinates (x : Fin 2 → ℝ) :
    orderedFixture.mulVec x 0 = x 0 ∧ orderedFixture.mulVec x 1 = x 0 + x 1 := by
  sorry

theorem balanced_fixture_bound {x : Fin 2 → ℝ} (hx : Positive x) :
    likelihood separationCounts
      (lawVector (fun _ => 0) (balancedFixture.mulVec x)) ≤ 1 / 64 := by
  sorry

theorem ordered_lengths_positive : Positive orderedLengths := by
  sorry

theorem ordered_fixture_likelihood :
    likelihood separationCounts
      (lawVector (fun _ => 0) (orderedFixture.mulVec orderedLengths)) = 25 / 1296 := by
  sorry

theorem four_taxon_score_separation {x : Fin 2 → ℝ} (hx : Positive x) :
    likelihood separationCounts (lawVector (fun _ => 0) (balancedFixture.mulVec x)) <
      likelihood separationCounts (lawVector (fun _ => 0) (orderedFixture.mulVec orderedLengths)) := by
  sorry

theorem four_taxon_profile_separation :
    profile separationCounts (fun _ => 0) balancedFixture <
      profile separationCounts (fun _ => 0) orderedFixture := by
  sorry

end LinkedTerracesChallenge
