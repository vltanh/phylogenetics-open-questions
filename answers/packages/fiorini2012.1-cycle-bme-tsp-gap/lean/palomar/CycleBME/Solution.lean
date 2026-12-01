import CycleBME.Main

namespace CycleBMEChallenge
open CycleBME
open scoped BigOperators
noncomputable section

theorem depth_times_mass_le_one (r : ℕ) :
    (r : ℝ) * dyadic r ≤ 1 := by
  exact CycleBME.depth_times_mass_le_one r

theorem depth_pointwise (d h : ℕ) :
    (d : ℝ) * dyadic d ≤ (h : ℝ) * dyadic d + dyadic h := by
  exact CycleBME.depth_pointwise d h

theorem expected_depth_bound {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (h : ℕ) :
    A.expectedDepth ≤ (h : ℝ) + (A.leaves.card : ℝ) * dyadic h := by
  exact CycleBME.expected_depth_bound A h

theorem total_clade_mass {α : Type*} [DecidableEq α]
    (A : CladeSystem α) :
    (∑ U ∈ A.nodes, A.mass U) = 1 + A.expectedDepth := by
  exact CycleBME.total_clade_mass A

theorem total_clade_mass_bound {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (h : ℕ) :
    (∑ U ∈ A.nodes, A.mass U) ≤
      (h : ℝ) + 1 + (A.leaves.card : ℝ) * dyadic h := by
  exact CycleBME.total_clade_mass_bound A h

theorem disjoint_clade_mass_bound {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (F : Finset (Finset α))
    (hd : (F : Set (Finset α)).Pairwise Disjoint) :
    (∑ U ∈ F, A.mass U) ≤ 1 := by
  exact CycleBME.disjoint_clade_mass_bound A F hd

theorem monochromatic_far_sides_compatible {α : Type*} [DecidableEq α]
    (X A B L R : Finset α) (hX : X = L ∪ R)
    (hA : A ⊆ X) (hB : B ⊆ X)
    (hAR : Disjoint A R ∨ R ⊆ A)
    (hBL : Disjoint B L ∨ L ⊆ B) : ¬ Incompatible X A B := by
  exact CycleBME.monochromatic_far_sides_compatible X A B L R hX hA hB hAR hBL

theorem common_boundary_vertex {ι α ν : Type*}
    [DecidableEq ι] [DecidableEq α] [DecidableEq ν]
    (I : Finset ι) (X : Finset α) (S : ι → Finset α) (B : ι → Finset ν)
    (hsub : ∀ i ∈ I, S i ⊆ X)
    (hne : ∀ i ∈ I, (B i).Nonempty)
    (hinc : (I : Set ι).Pairwise (fun i j => Incompatible X (S i) (S j)))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, Disjoint (B i) (B j) →
      ∃ L R : Finset α, X = L ∪ R ∧
        (Disjoint (S i) R ∨ R ⊆ S i) ∧
        (Disjoint (S j) L ∨ L ⊆ S j))
    (hhelly : (∀ i ∈ I, (B i).Nonempty) →
      (I : Set ι).Pairwise (fun i j => ¬ Disjoint (B i) (B j)) →
      ∃ v, ∀ i ∈ I, v ∈ B i) :
    ∃ v, ∀ i ∈ I, v ∈ B i := by
  exact CycleBME.common_boundary_vertex I X S B hsub hne hinc hsep hhelly

theorem endpoint_union {α : Type*} [DecidableEq α]
    (S U V M : Finset α) (hc : S ⊆ (U ∪ V) ∪ M)
    (hU : U ⊆ S) (hV : V ⊆ S) (hm : Disjoint S M) : S = U ∪ V := by
  exact CycleBME.endpoint_union S U V M hc hU hV hm

theorem reanchor_product (a b : ℕ) (w p q : ℝ)
    (hw : w = 2 - dyadic (a + b))
    (hp : p = dyadic a) (hq : q = dyadic b) :
    cutDeficit w = p * q := by
  exact CycleBME.reanchor_product a b w p q hw hp hq

theorem reanchor_low_cut {α : Type*} [DecidableEq α]
    (S U V M : Finset α) (a b : ℕ) (w p q : ℝ)
    (hc : S ⊆ (U ∪ V) ∪ M) (hU : U ⊆ S) (hV : V ⊆ S)
    (hm : Disjoint S M) (hw : w = 2 - dyadic (a + b))
    (hp : p = dyadic a) (hq : q = dyadic b) :
    S = U ∪ V ∧ cutDeficit w = p * q := by
  exact CycleBME.reanchor_low_cut S U V M a b w p q hc hU hV hm hw hp hq

theorem second_clades_disjoint {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop)
    (hi : PairwiseIncompatiblePairs X A B R)
    {U V V' : Finset α} (hU : U ∈ A.nodes)
    (hV : V ∈ B.nodes) (hV' : V' ∈ B.nodes)
    (hR : R U V) (hR' : R U V') (hne : V ≠ V') :
    Disjoint V V' := by
  exact CycleBME.second_clades_disjoint X A B R hi hU hV hV' hR hR' hne

theorem no_nested_pair_mass_bound {α : Type*} [DecidableEq α]
    (A B : CladeSystem α) (R : Finset α → Finset α → Prop)
    (hi : NoNestedUnions A B R) :
    pairMass A B R ≤ ∑ U ∈ A.nodes, A.mass U := by
  exact CycleBME.no_nested_pair_mass_bound A B R hi

theorem pair_mass_bound {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop)
    (hi : PairwiseIncompatiblePairs X A B R) :
    pairMass A B R ≤ ∑ U ∈ A.nodes, A.mass U := by
  exact CycleBME.pair_mass_bound X A B R hi

theorem pair_mass_quantitative {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop)
    (hi : PairwiseIncompatiblePairs X A B R) (n h : ℕ)
    (hN : A.leaves.card ≤ n) :
    pairMass A B R ≤ (h : ℝ) + 1 + (n : ℝ) * dyadic h := by
  exact CycleBME.pair_mass_quantitative X A B R hi n h hN

theorem three_branch_family_bound {α : Type*} [DecidableEq α]
    (X : Finset α) (A B C : CladeSystem α)
    (RAB RBC RCA : Finset α → Finset α → Prop)
    (hAB : PairwiseIncompatiblePairs X A B RAB)
    (hBC : PairwiseIncompatiblePairs X B C RBC)
    (hCA : PairwiseIncompatiblePairs X C A RCA)
    (n h : ℕ) (hN : A.leaves.card + B.leaves.card + C.leaves.card ≤ n)
    (s : ℝ) (hs : s ≤ 1 + pairMass A B RAB + pairMass B C RBC +
      pairMass C A RCA) :
    s ≤ familyBound n h := by
  exact CycleBME.three_branch_family_bound X A B C RAB RBC RCA hAB hBC hCA n h hN s hs

theorem cut_ge_two_sub_deficit (w : ℝ) : 2 - cutDeficit w ≤ w := by
  exact CycleBME.cut_ge_two_sub_deficit w

theorem singleton_deficit_bound (w : ℝ) (hw : 1 ≤ w) :
    cutDeficit w ≤ 1 := by
  exact CycleBME.singleton_deficit_bound w hw

theorem cycle_from_two_classes_remainder (n h : ℕ) (F d₁ d₂ d₃ η : ℝ)
    (hscore : 2 * (n : ℝ) - (d₁ + d₂ + d₃) ≤ F)
    (h1 : d₁ ≤ familyBound n h) (h2 : d₂ ≤ familyBound n h)
    (h3 : d₃ ≤ η) :
    2 * (n : ℝ) - 2 * familyBound n h - η ≤ F := by
  exact CycleBME.cycle_from_two_classes_remainder n h F d₁ d₂ d₃ η hscore h1 h2 h3

theorem cycle_from_two_classes (n h : ℕ) (F d₁ d₂ d₃ : ℝ)
    (hscore : 2 * (n : ℝ) - (d₁ + d₂ + d₃) ≤ F)
    (h1 : d₁ ≤ familyBound n h) (h2 : d₂ ≤ familyBound n h)
    (h3 : d₃ ≤ 1) : cycleLower n h ≤ F := by
  exact CycleBME.cycle_from_two_classes n h F d₁ d₂ d₃ hscore h1 h2 h3

theorem cycle_ratio_bound (n h : ℕ) (hn : 0 < n) (F : ℝ)
    (hF : cycleLower n h ≤ F) :
    2 - 2 * dyadic h - (6 * (h : ℝ) + 9) / (n : ℝ) ≤ F / (n : ℝ) := by
  exact CycleBME.cycle_ratio_bound n h hn F hF

theorem cycle_epsilon (n h : ℕ) (hn : 0 < n) (F ε : ℝ)
    (hF : cycleLower n h ≤ F)
    (hu : F ≤ 2 * ((n : ℝ) - 1))
    (he1 : 2 * dyadic h < ε / 2)
    (he2 : (6 * (h : ℝ) + 9) / (n : ℝ) < ε / 2) :
    2 - ε < F / (n : ℝ) ∧ F / (n : ℝ) < 2 := by
  exact CycleBME.cycle_epsilon n h hn F ε hF hu he1 he2

theorem cycle_ratio_tendsto (F : ℕ → ℝ)
    (hl : ∀ n ≥ 3, ∀ h, cycleLower n h ≤ F n)
    (hu : ∀ n ≥ 3, F n ≤ 2 * ((n : ℝ) - 1)) :
    Filter.Tendsto (fun n : ℕ => F n / (n : ℝ)) Filter.atTop (nhds 2) := by
  exact CycleBME.cycle_ratio_tendsto F hl hu

theorem weighted_deficit_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (δ weight : ι → ℝ) (a C : ℝ)
    (hδ : ∀ i ∈ I, 0 ≤ δ i)
    (hweight : ∀ i ∈ I, weight i ≤ a) (ha : 0 ≤ a)
    (hC : ∑ i ∈ I, δ i ≤ C) :
    (∑ i ∈ I, weight i * δ i) ≤ a * C := by
  exact CycleBME.weighted_deficit_bound I δ weight a C hδ hweight ha hC

theorem weighted_class_cut_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (w weight : ι → ℝ) (a C : ℝ)
    (hweight : ∀ i ∈ I, 0 ≤ weight i)
    (hmax : ∀ i ∈ I, weight i ≤ a) (ha : 0 ≤ a)
    (hC : ∑ i ∈ I, cutDeficit (w i) ≤ C) :
    2 * (∑ i ∈ I, weight i) - a * C ≤ ∑ i ∈ I, weight i * w i := by
  exact CycleBME.weighted_class_cut_bound I w weight a C hweight hmax ha hC

theorem weighted_split_certificate {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (K : Finset κ) (I : κ → Finset ι) (w weight : ι → ℝ)
    (a : κ → ℝ) (C F : ℝ)
    (hweight : ∀ c ∈ K, ∀ i ∈ I c, 0 ≤ weight i)
    (hmax : ∀ c ∈ K, ∀ i ∈ I c, weight i ≤ a c)
    (ha : ∀ c ∈ K, 0 ≤ a c)
    (hC : ∀ c ∈ K, ∑ i ∈ I c, cutDeficit (w i) ≤ C)
    (hscore : F = 2 * (∑ c ∈ K, ∑ i ∈ I c, weight i * w i)) :
    4 * (∑ c ∈ K, ∑ i ∈ I c, weight i) -
      2 * C * (∑ c ∈ K, a c) ≤ F := by
  exact CycleBME.weighted_split_certificate K I w weight a C F hweight hmax ha hC hscore

end
end CycleBMEChallenge
