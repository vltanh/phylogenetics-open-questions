import Mathlib

noncomputable section

/-!
Actual linear-algebra core of the generalized flag-chord certificate.
Coordinate-span membership, intersections and downset canonicality are proved
for a genuine basis.  The partition-flat test is proved by identifying a
partition-difference span with the kernel of its class-collapse map and using
rank-nullity.  Simultaneous-basis existence and the concrete tree-space
spectral/quotient construction remain the paper's explicit foundations.
-/

open scoped BigOperators

namespace ApartmentGeodesics

def basisSubsetSpan {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (S : Set ι) : Submodule ℝ V :=
  Submodule.span ℝ (b '' S)

theorem basisSubsetSpan_mem_iff {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (S : Set ι) (x : V) :
    x ∈ basisSubsetSpan b S ↔ ∀ i, i ∉ S → b.repr x i = 0 := by
  classical
  rw [basisSubsetSpan, b.mem_span_image]
  constructor
  · intro h i hi
    by_contra hn
    exact hi (h (Finsupp.mem_support_iff.mpr hn))
  · intro h i hi
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hi) (h i hn)

/-- The dual-coordinate equality used by the executable recognition test. -/
theorem difference_mem_basisSubsetSpan {ι V : Type*}
    [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V)
    (S : Set ι) (x y : V) :
    x-y ∈ basisSubsetSpan b S ↔
      ∀ i, i ∉ S → b.repr x i = b.repr y i := by
  rw [basisSubsetSpan_mem_iff]
  simp only [map_sub, Finsupp.sub_apply, sub_eq_zero]

theorem basisSubsetSpan_inter {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (S T : Set ι) :
    basisSubsetSpan b (S ∩ T) = basisSubsetSpan b S ⊓ basisSubsetSpan b T := by
  ext x
  simp only [basisSubsetSpan, b.mem_span_image, Submodule.mem_inf,
    Set.subset_inter_iff]

/-- Every affine threshold is a downset in the two endpoint orders. -/
theorem affine_threshold_downset {ι : Type*} (a c : ι → ℝ)
    (s r : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i j : ι)
    (ha : a i ≤ a j) (hc : c i ≤ c j)
    (hj : (1-s)*a j+s*c j ≤ r) :
    (1-s)*a i+s*c i ≤ r := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs1)
  have h₂ := mul_le_mul_of_nonneg_left hc hs0
  linarith

/-- A downset span is intrinsically the sum of its rectangular prefix spans. -/
theorem downset_span_rectangles {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (ρ σ : ι → ℕ) (D : Set ι)
    (hD : ∀ i ∈ D, ∀ k, ρ k ≤ ρ i → σ k ≤ σ i → k ∈ D) :
    basisSubsetSpan b D =
      ⨆ i, ⨆ (_ : i ∈ D),
        basisSubsetSpan b {k | ρ k ≤ ρ i ∧ σ k ≤ σ i} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    have hle : basisSubsetSpan b {k | ρ k ≤ ρ i ∧ σ k ≤ σ i} ≤
        ⨆ j, ⨆ (_ : j ∈ D),
          basisSubsetSpan b {k | ρ k ≤ ρ j ∧ σ k ≤ σ j} :=
      le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    apply hle
    exact Submodule.subset_span ⟨i, ⟨le_rfl, le_rfl⟩, rfl⟩
  · refine iSup_le fun i => iSup_le fun hi => ?_
    apply Submodule.span_mono
    apply Set.image_mono
    intro k hk
    exact hD i hi k hk.1 hk.2

theorem downset_span_intersections {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (ρ σ : ι → ℕ) (D : Set ι)
    (hD : ∀ i ∈ D, ∀ k, ρ k ≤ ρ i → σ k ≤ σ i → k ∈ D) :
    basisSubsetSpan b D =
      ⨆ i, ⨆ (_ : i ∈ D),
        (basisSubsetSpan b {k | ρ k ≤ ρ i} ⊓
         basisSubsetSpan b {k | σ k ≤ σ i}) := by
  simp only [← basisSubsetSpan_inter]
  exact downset_span_rectangles b ρ σ D hD

/-- Changing the simultaneous adapted basis leaves every chord threshold fixed. -/
theorem common_flag_downset_independent {ι V : Type*}
    [AddCommGroup V] [Module ℝ V] (b c : Module.Basis ι ℝ V)
    (ρ σ : ι → ℕ) (D : Set ι)
    (hD : ∀ i ∈ D, ∀ k, ρ k ≤ ρ i → σ k ≤ σ i → k ∈ D)
    (hρ : ∀ j, basisSubsetSpan b {k | ρ k ≤ j} =
                 basisSubsetSpan c {k | ρ k ≤ j})
    (hσ : ∀ j, basisSubsetSpan b {k | σ k ≤ j} =
                 basisSubsetSpan c {k | σ k ≤ j}) :
    basisSubsetSpan b D = basisSubsetSpan c D := by
  rw [downset_span_intersections b ρ σ D hD,
    downset_span_intersections c ρ σ D hD]
  simp only [hρ, hσ]

def partitionDifferenceSpan {X Y V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis X ℝ V) (p : X → Y) : Submodule ℝ V :=
  Submodule.span ℝ {v | ∃ i j, p i = p j ∧ v = b i-b j}

noncomputable def partitionCollapse {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W) (p : X → Y) : V →ₗ[ℝ] W :=
  b.constr ℝ (fun i => c (p i))

theorem partitionCollapse_basis {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W) (p : X → Y) (i : X) :
    partitionCollapse b c p (b i) = c (p i) := by
  simp [partitionCollapse]

theorem partitionDifferenceSpan_le_ker {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W) (p : X → Y) :
    partitionDifferenceSpan b p ≤ LinearMap.ker (partitionCollapse b c p) := by
  apply Submodule.span_le.mpr
  rintro v ⟨i, j, hij, rfl⟩
  change partitionCollapse b c p (b i - b j) = 0
  simp only [map_sub, partitionCollapse_basis, hij, sub_self]

theorem partitionCollapse_section {X Y V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W)
    (p : X → Y) (s : Y → X) (hs : ∀ y, p (s y) = y) :
    (partitionCollapse b c p).comp (c.constr ℝ (fun y => b (s y))) =
      LinearMap.id := by
  apply c.ext
  intro y
  simp [partitionCollapse, hs]

/-- The partition span is an actual kernel, not a numerical definition. -/
theorem partitionDifferenceSpan_eq_ker {X Y V W : Type*} [Fintype X]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis X ℝ V) (c : Module.Basis Y ℝ W)
    (p : X → Y) (s : Y → X) (hs : ∀ y, p (s y) = y) :
    partitionDifferenceSpan b p = LinearMap.ker (partitionCollapse b c p) := by
  classical
  apply le_antisymm (partitionDifferenceSpan_le_ker b c p)
  intro x hx
  let L : V →ₗ[ℝ] V :=
    (c.constr ℝ (fun y => b (s y))).comp (partitionCollapse b c p)
  have hgen : ∀ i, b i-L (b i) ∈ partitionDifferenceSpan b p := by
    intro i
    have heq : b i-L (b i) = b i-b (s (p i)) := by
      simp [L, partitionCollapse]
    rw [heq]
    exact Submodule.subset_span ⟨i, s (p i), (hs (p i)).symm, rfl⟩
  have hsum : (∑ i, b.repr x i • (b i-L (b i))) ∈
      partitionDifferenceSpan b p :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hgen i))
  have hmap : (∑ i, b.repr x i • L (b i)) = L x := by
    calc
      _ = L (∑ i, b.repr x i • b i) := by rw [map_sum]; simp only [map_smul]
      _ = L x := by rw [b.sum_repr]
  have hdecomp : (∑ i, b.repr x i • (b i-L (b i))) = x-L x := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, b.sum_repr, hmap]
  have hz : L x = 0 := by
    have hker : partitionCollapse b c p x = 0 := hx
    simp [L, hker]
  rw [hdecomp, hz, sub_zero] at hsum
  exact hsum

/-- Dimension equals the number of leaves minus the number of classes. -/
theorem partitionDifferenceSpan_dimension {X Y V : Type*} [Fintype X] [Fintype Y]
    [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis X ℝ V) (p : X → Y) (hp : Function.Surjective p) :
    Module.finrank ℝ (partitionDifferenceSpan b p) + Fintype.card Y =
      Fintype.card X := by
  classical
  letI : Module.Finite ℝ V := Module.Finite.of_basis b
  let c := Pi.basisFun ℝ Y
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  have hsec := partitionCollapse_section b c p s hs
  have hsurj : Function.Surjective (partitionCollapse b c p) := by
    intro y
    refine ⟨(c.constr ℝ (fun j => b (s j))) y, ?_⟩
    have he := congrArg (fun f : (Y → ℝ) →ₗ[ℝ] (Y → ℝ) => f y) hsec
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using he
  have hd := (partitionCollapse b c p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    ← partitionDifferenceSpan_eq_ker b c p s hs,
    Module.finrank_eq_card_basis c, Module.finrank_eq_card_basis b] at hd
  omega

/-- Equality classes of basis differences form an equivalence relation. -/
def differenceSetoid {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis X ℝ V) (U : Submodule ℝ V) : Setoid X where
  r i j := b i-b j ∈ U
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp
    · intro i j hij
      have h := U.neg_mem hij
      simpa only [neg_sub] using h
    · intro i j k hij hjk
      have h := U.add_mem hij hjk
      simpa only [sub_add_sub_cancel] using h

/-- Complete partition-flat recognition with genuine linear subspaces.
`p` labels precisely the classes of differences lying in `U`. -/
theorem partition_flat_rank_test {X Y V : Type*} [Fintype X] [Fintype Y]
    [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis X ℝ V) (U : Submodule ℝ V)
    (p : X → Y) (hp : Function.Surjective p)
    (hlabel : ∀ i j, p i = p j ↔ b i-b j ∈ U) :
    U = partitionDifferenceSpan b p ↔
      Module.finrank ℝ U + Fintype.card Y = Fintype.card X := by
  letI : Module.Finite ℝ V := Module.Finite.of_basis b
  have hle : partitionDifferenceSpan b p ≤ U := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, j, hij, rfl⟩
    exact (hlabel i j).mp hij
  have hd := partitionDifferenceSpan_dimension b p hp
  constructor
  · intro h
    rw [h]
    exact hd
  · intro h
    have hr : Module.finrank ℝ (partitionDifferenceSpan b p) =
        Module.finrank ℝ U := by omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hr).symm

/-- The strict-extension quartet never exposes its bad singleton direction. -/
theorem crossing_quartet_no_bad_prefix (s : ℝ) :
    min (1+8*s) (9-8*s) ≤ 5 := by
  by_cases h : 1+8*s ≤ 5
  · exact le_trans (min_le_left _ _) h
  · have h' : 9-8*s ≤ 5 := by linarith
    exact le_trans (min_le_right _ _) h'

theorem crossing_quartet_squared_distance :
    (1-9 : ℝ)^2+(8-8 : ℝ)^2+(9-1 : ℝ)^2 = 128 := by
  norm_num

end ApartmentGeodesics

end
