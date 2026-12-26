import CycleBME.Defs

namespace CycleBME

open scoped BigOperators

noncomputable section

@[simp] theorem dyadic_zero : dyadic 0 = 1 := by simp [dyadic]

theorem dyadic_nonneg (d : ℕ) : 0 ≤ dyadic d := by
  exact pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) d

theorem dyadic_pos (d : ℕ) : 0 < dyadic d := by
  exact pow_pos (by norm_num : (0 : ℝ) < 1 / 2) d

theorem dyadic_le_one (d : ℕ) : dyadic d ≤ 1 := by
  exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)

@[simp] theorem dyadic_add (a b : ℕ) :
    dyadic (a + b) = dyadic a * dyadic b := by
  exact pow_add (1 / 2 : ℝ) a b

@[simp] theorem dyadic_succ (d : ℕ) :
    dyadic (d + 1) = dyadic d / 2 := by
  simp [dyadic, pow_succ, div_eq_mul_inv]

/-- Elementary estimate used for the finite depth tail. -/
theorem depth_times_mass_le_one (r : ℕ) :
    (r : ℝ) * dyadic r ≤ 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      have hp := dyadic_le_one r
      rw [dyadic_succ, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Pointwise form of the depth certificate, without logarithms or entropy. -/
theorem depth_pointwise (d h : ℕ) :
    (d : ℝ) * dyadic d ≤ (h : ℝ) * dyadic d + dyadic h := by
  by_cases hdh : d ≤ h
  · have hc : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast hdh
    have hmul := mul_le_mul_of_nonneg_right hc (dyadic_nonneg d)
    linarith [dyadic_nonneg h]
  · have hd : d = h + (d - h) := by omega
    have hr := depth_times_mass_le_one (d - h)
    have hh := dyadic_nonneg h
    have hm := mul_le_mul_of_nonneg_left hr hh
    rw [hd, Nat.cast_add, dyadic_add]
    nlinarith

/-- Lemma 5, expected-depth half: Kraft plus a leafwise inequality. -/
theorem expected_depth_bound {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (h : ℕ) :
    A.expectedDepth ≤ (h : ℝ) + (A.leaves.card : ℝ) * dyadic h := by
  unfold CladeSystem.expectedDepth
  calc
    _ ≤ ∑ x ∈ A.leaves,
        ((h : ℝ) * dyadic (A.depth x) + dyadic h) := by
      apply Finset.sum_le_sum
      intro x hx
      exact depth_pointwise (A.depth x) h
    _ = (h : ℝ) * (∑ x ∈ A.leaves, dyadic (A.depth x)) +
        (A.leaves.card : ℝ) * dyadic h := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ = _ := by rw [A.kraft]; ring

/-- Finite double-counting identity behind the total clade mass. -/
theorem total_clade_mass {α : Type*} [DecidableEq α]
    (A : CladeSystem α) :
    (∑ U ∈ A.nodes, A.mass U) = 1 + A.expectedDepth := by
  classical
  unfold CladeSystem.mass
  rw [Finset.sum_comm]
  have fiber (x : α) :
      (∑ U ∈ A.nodes, if x ∈ U then dyadic (A.depth x) else 0) =
      ((A.nodes.filter (fun U => x ∈ U)).card : ℝ) * dyadic (A.depth x) := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [fiber]
  calc
    _ = ∑ x ∈ A.leaves,
        ((A.depth x : ℝ) + 1) * dyadic (A.depth x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [A.ancestor_count x hx]
      simp
    _ = A.expectedDepth + 1 := by
      simp_rw [add_mul, one_mul]
      rw [Finset.sum_add_distrib, A.kraft]
      rfl
    _ = 1 + A.expectedDepth := by ring

/-- Complete explicit form of the clade-mass bound. -/
theorem total_clade_mass_bound {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (h : ℕ) :
    (∑ U ∈ A.nodes, A.mass U) ≤
      (h : ℝ) + 1 + (A.leaves.card : ℝ) * dyadic h := by
  rw [total_clade_mass]
  linarith [expected_depth_bound A h]

theorem mass_nonneg {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (U : Finset α) : 0 ≤ A.mass U := by
  unfold CladeSystem.mass
  apply Finset.sum_nonneg
  intro x hx
  split_ifs
  · exact dyadic_nonneg _
  · exact le_rfl

/-- Disjoint clades have total probability at most one. -/
theorem disjoint_clade_mass_bound {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (F : Finset (Finset α))
    (hd : (F : Set (Finset α)).Pairwise Disjoint) :
    (∑ U ∈ F, A.mass U) ≤ 1 := by
  classical
  unfold CladeSystem.mass
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ x ∈ A.leaves, dyadic (A.depth x) := by
      apply Finset.sum_le_sum
      intro x hx
      have hc : (F.filter (fun U => x ∈ U)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro U hU V hV
        by_contra hne
        have dUV := hd (Finset.mem_filter.mp hU).1
          (Finset.mem_filter.mp hV).1 hne
        exact Finset.disjoint_left.mp dUV
          (Finset.mem_filter.mp hU).2 (Finset.mem_filter.mp hV).2
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcr : ((F.filter (fun U => x ∈ U)).card : ℝ) ≤ 1 := by
        exact_mod_cast hc
      simpa using mul_le_mul_of_nonneg_right hcr (dyadic_nonneg (A.depth x))
    _ = 1 := A.kraft

theorem incompatible_not_subset {α : Type*} [DecidableEq α]
    {X A B : Finset α} (h : Incompatible X A B) : ¬ A ⊆ B := by
  rcases h.2.1 with ⟨x, hx⟩
  intro hsub
  exact (Finset.mem_sdiff.mp hx).2 (hsub (Finset.mem_sdiff.mp hx).1)

theorem incompatible_not_disjoint {α : Type*} [DecidableEq α]
    {X A B : Finset α} (h : Incompatible X A B) : ¬ Disjoint A B := by
  rcases h.1 with ⟨x, hx⟩
  intro hd
  exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hx).1
    (Finset.mem_inter.mp hx).2

/-- Set-theoretic step in Lemma 3: opposite-side supports cannot cross. -/
theorem separated_supports_compatible {α : Type*} [DecidableEq α]
    (X A B L R : Finset α) (hLR : Disjoint L R)
    (hA : A ⊆ L) (hB : B ⊆ R) : ¬ Incompatible X A B := by
  intro hi
  apply incompatible_not_disjoint hi
  apply Finset.disjoint_left.mpr
  intro x hxA hxB
  exact Finset.disjoint_left.mp hLR (hA hxA) (hB hxB)

/-- Lemma 3 before orientation: monochromatic far components force compatibility.
The graph-theoretic fact that a connecting edge supplies these components is
an explicit background bridge, as stated in the paper's formal-boundary table. -/
theorem monochromatic_far_sides_compatible {α : Type*} [DecidableEq α]
    (X A B L R : Finset α) (hX : X = L ∪ R)
    (hA : A ⊆ X) (hB : B ⊆ X)
    (hAR : Disjoint A R ∨ R ⊆ A)
    (hBL : Disjoint B L ∨ L ⊆ B) : ¬ Incompatible X A B := by
  have left_support (h : Disjoint A R) : A ⊆ L := by
    intro x hx
    have hxin : x ∈ L ∪ R := by simpa [← hX] using hA hx
    rcases Finset.mem_union.mp hxin with hL | hR
    · exact hL
    · exact False.elim (Finset.disjoint_left.mp h hx hR)
  have right_support (h : Disjoint B L) : B ⊆ R := by
    intro x hx
    have hxin : x ∈ L ∪ R := by simpa [← hX] using hB hx
    rcases Finset.mem_union.mp hxin with hL | hR
    · exact False.elim (Finset.disjoint_left.mp h hx hL)
    · exact hR
  intro hi
  rcases hAR with hdAR | hRA <;> rcases hBL with hdBL | hLB
  · rcases hi.1 with ⟨x, hx⟩
    have hxA := (Finset.mem_inter.mp hx).1
    have hxB := (Finset.mem_inter.mp hx).2
    exact Finset.disjoint_left.mp hdAR hxA (right_support hdBL hxB)
  · exact incompatible_not_subset hi (fun x hx => hLB (left_support hdAR hx))
  · rcases hi.2.2.1 with ⟨x, hx⟩
    exact (Finset.mem_sdiff.mp hx).2
      (hRA (right_support hdBL (Finset.mem_sdiff.mp hx).1))
  · rcases hi.2.2.2 with ⟨x, hx⟩
    have hxX := (Finset.mem_sdiff.mp hx).1
    have hxout := (Finset.mem_sdiff.mp hx).2
    have hxin : x ∈ L ∪ R := by simpa [← hX] using hxX
    rcases Finset.mem_union.mp hxin with hxL | hxR
    · exact hxout (Finset.mem_union_right A (hLB hxL))
    · exact hxout (Finset.mem_union_left B (hRA hxR))

/-- Common boundary vertex from the standard tree separation and Helly facts.
The separating edge is expressed by its two leaf sides. This theorem proves the
new incompatibility step; it does not assume pairwise intersection as a premise. -/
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
  apply hhelly hne
  intro i hi j hj hij hd
  rcases hsep i hi j hj hd with ⟨L, R, hX, hL, hR⟩
  exact monochromatic_far_sides_compatible X (S i) (S j) L R hX
    (hsub i hi) (hsub j hj) hL hR (hinc hi hj hij)

/-- A published path-color description yields exactly the two endpoint clades. -/
theorem endpoint_union {α : Type*} [DecidableEq α]
    (S U V M : Finset α) (hc : S ⊆ (U ∪ V) ∪ M)
    (hU : U ⊆ S) (hV : V ⊆ S) (hm : Disjoint S M) : S = U ∪ V := by
  apply Finset.Subset.antisymm
  · intro x hx
    rcases Finset.mem_union.mp (hc hx) with huv | hM
    · exact huv
    · exact False.elim (Finset.disjoint_left.mp hm hx hM)
  · exact Finset.union_subset hU hV

/-- Explicit reanchoring arithmetic, including endpoints at depth zero. -/
theorem reanchor_product (a b : ℕ) (w p q : ℝ)
    (hw : w = 2 - dyadic (a + b))
    (hp : p = dyadic a) (hq : q = dyadic b) :
    cutDeficit w = p * q := by
  subst w
  subst p
  subst q
  unfold cutDeficit
  have hd := dyadic_nonneg (a + b)
  rw [show (2 : ℝ) - (2 - dyadic (a + b)) = dyadic (a + b) by ring]
  rw [max_eq_right hd, dyadic_add]

/-- Lemma 4 in the explicit path-partition and rooted-clade coordinates. -/
theorem reanchor_low_cut {α : Type*} [DecidableEq α]
    (S U V M : Finset α) (a b : ℕ) (w p q : ℝ)
    (hc : S ⊆ (U ∪ V) ∪ M) (hU : U ⊆ S) (hV : V ⊆ S)
    (hm : Disjoint S M) (hw : w = 2 - dyadic (a + b))
    (hp : p = dyadic a) (hq : q = dyadic b) :
    S = U ∪ V ∧ cutDeficit w = p * q := by
  exact ⟨endpoint_union S U V M hc hU hV hm,
    reanchor_product a b w p q hw hp hq⟩

/-- The crucial packing fiber: equal first clades force disjoint second clades. -/
theorem second_clades_disjoint {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop)
    (hi : PairwiseIncompatiblePairs X A B R)
    {U V V' : Finset α} (hU : U ∈ A.nodes)
    (hV : V ∈ B.nodes) (hV' : V' ∈ B.nodes)
    (hR : R U V) (hR' : R U V') (hne : V ≠ V') :
    Disjoint V V' := by
  have hinc := hi U hU V hV hR U hU V' hV' hR' (Or.inr hne)
  rcases B.laminar V hV V' hV' with hd | hsub | hsub
  · exact hd
  · exfalso
    apply incompatible_not_subset hinc
    exact Finset.union_subset_union_right hsub
  · exfalso
    have hinc' := hi U hU V' hV' hR' U hU V hV hR (Or.inr hne.symm)
    apply incompatible_not_subset hinc'
    exact Finset.union_subset_union_right hsub

/-- Lemma 6 with exactly its manuscript hypothesis, before specializing to cuts. -/
theorem no_nested_pair_mass_bound {α : Type*} [DecidableEq α]
    (A B : CladeSystem α) (R : Finset α → Finset α → Prop)
    (hi : NoNestedUnions A B R) :
    pairMass A B R ≤ ∑ U ∈ A.nodes, A.mass U := by
  classical
  unfold pairMass
  apply Finset.sum_le_sum
  intro U hU
  have hd : ((B.nodes.filter (fun V => R U V)) : Set (Finset α)).Pairwise Disjoint := by
    intro V hV V' hV' hne
    have hVn := (Finset.mem_filter.mp hV).1
    have hVn' := (Finset.mem_filter.mp hV').1
    have hRV := (Finset.mem_filter.mp hV).2
    have hRV' := (Finset.mem_filter.mp hV').2
    rcases B.laminar V hVn V' hVn' with hd | hs | hs
    · exact hd
    · exact False.elim (hi U hU V hVn hRV U hU V' hVn' hRV'
        (Or.inr hne) (Finset.union_subset_union_right hs))
    · exact False.elim (hi U hU V' hVn' hRV' U hU V hVn hRV
        (Or.inr hne.symm) (Finset.union_subset_union_right hs))
  have hf := disjoint_clade_mass_bound B (B.nodes.filter (fun V => R U V)) hd
  rw [Finset.sum_filter] at hf
  simpa using mul_le_mul_of_nonneg_left hf (mass_nonneg A U)

/-- Lemma 6: the exact clade relation, not a bound assumed of its mass. -/
theorem pair_mass_bound {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop)
    (hi : PairwiseIncompatiblePairs X A B R) :
    pairMass A B R ≤ ∑ U ∈ A.nodes, A.mass U := by
  classical
  unfold pairMass
  apply Finset.sum_le_sum
  intro U hU
  have hd : ((B.nodes.filter (fun V => R U V)) : Set (Finset α)).Pairwise Disjoint := by
    intro V hV V' hV' hne
    exact second_clades_disjoint X A B R hi hU
      (Finset.mem_filter.mp hV).1 (Finset.mem_filter.mp hV').1
      (Finset.mem_filter.mp hV).2 (Finset.mem_filter.mp hV').2 hne
  have hf := disjoint_clade_mass_bound B (B.nodes.filter (fun V => R U V)) hd
  rw [Finset.sum_filter] at hf
  simpa using mul_le_mul_of_nonneg_left hf (mass_nonneg A U)

/-- Quantitative packing on a literal finite relation of rooted clades. -/
theorem pair_mass_quantitative {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop)
    (hi : PairwiseIncompatiblePairs X A B R) (n h : ℕ)
    (hN : A.leaves.card ≤ n) :
    pairMass A B R ≤ (h : ℝ) + 1 + (n : ℝ) * dyadic h := by
  have h1 := pair_mass_bound X A B R hi
  have h2 := total_clade_mass_bound A h
  have hc : (A.leaves.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN
  have hm := mul_le_mul_of_nonneg_right hc (dyadic_nonneg h)
  linarith

/-- Aggregation after the common-vertex representation has been supplied. -/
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
  have h1 := pair_mass_quantitative X A B RAB hAB A.leaves.card h le_rfl
  have h2 := pair_mass_quantitative X B C RBC hBC B.leaves.card h le_rfl
  have h3 := pair_mass_quantitative X C A RCA hCA C.leaves.card h le_rfl
  have hc : (A.leaves.card : ℝ) + (B.leaves.card : ℝ) +
      (C.leaves.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN
  have hm := mul_le_mul_of_nonneg_right hc (dyadic_nonneg h)
  unfold familyBound
  nlinarith

/-- Every real cut weight is at least two minus its positive deficit. -/
theorem cut_ge_two_sub_deficit (w : ℝ) : 2 - cutDeficit w ≤ w := by
  unfold cutDeficit
  have := le_max_right (0 : ℝ) (2 - w)
  linarith

/-- Cut floor, used only for the odd cycle's remaining singleton. -/
theorem singleton_deficit_bound (w : ℝ) (hw : 1 ≤ w) :
    cutDeficit w ≤ 1 := by
  unfold cutDeficit
  apply max_le
  · norm_num
  · linarith

/-- Parity-sensitive form of the manuscript's cycle inequality. -/
theorem cycle_from_two_classes_remainder (n h : ℕ) (F d₁ d₂ d₃ η : ℝ)
    (hscore : 2 * (n : ℝ) - (d₁ + d₂ + d₃) ≤ F)
    (h1 : d₁ ≤ familyBound n h) (h2 : d₂ ≤ familyBound n h)
    (h3 : d₃ ≤ η) :
    2 * (n : ℝ) - 2 * familyBound n h - η ≤ F := by
  linarith

/-- Two incompatible classes and an optional singleton give the cycle certificate. -/
theorem cycle_from_two_classes (n h : ℕ) (F d₁ d₂ d₃ : ℝ)
    (hscore : 2 * (n : ℝ) - (d₁ + d₂ + d₃) ≤ F)
    (h1 : d₁ ≤ familyBound n h) (h2 : d₂ ≤ familyBound n h)
    (h3 : d₃ ≤ 1) : cycleLower n h ≤ F := by
  unfold cycleLower
  linarith

/-- Scalar form of the finite-n theorem, used in the epsilon proof. -/
theorem cycle_ratio_bound (n h : ℕ) (hn : 0 < n) (F : ℝ)
    (hF : cycleLower n h ≤ F) :
    2 - 2 * dyadic h - (6 * (h : ℝ) + 9) / (n : ℝ) ≤ F / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply (le_div_iff₀ hnR).mpr
  have hid : (2 - 2 * dyadic h - (6 * (h : ℝ) + 9) / (n : ℝ)) *
      (n : ℝ) = cycleLower n h := by
    unfold cycleLower familyBound
    field_simp [ne_of_gt hnR] <;> ring
  rw [hid]
  exact hF

/-- Explicit epsilon consequence; choices of h and n are independent finite choices. -/
theorem cycle_epsilon (n h : ℕ) (hn : 0 < n) (F ε : ℝ)
    (hF : cycleLower n h ≤ F)
    (hu : F ≤ 2 * ((n : ℝ) - 1))
    (he1 : 2 * dyadic h < ε / 2)
    (he2 : (6 * (h : ℝ) + 9) / (n : ℝ) < ε / 2) :
    2 - ε < F / (n : ℝ) ∧ F / (n : ℝ) < 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · have hl := cycle_ratio_bound n h hn F hF
    linarith
  · apply (div_lt_iff₀ hnR).mpr
    linarith

/-- Parameterized family bounds imply the actual sequence limit. -/
theorem cycle_ratio_tendsto (F : ℕ → ℝ)
    (hl : ∀ n ≥ 3, ∀ h, cycleLower n h ≤ F n)
    (hu : ∀ n ≥ 3, F n ≤ 2 * ((n : ℝ) - 1)) :
    Filter.Tendsto (fun n : ℕ => F n / (n : ℝ)) Filter.atTop (nhds 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Filter.Tendsto (fun h : ℕ => dyadic h) Filter.atTop (nhds 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsmall : ∀ᶠ h : ℕ in Filter.atTop, 2 * dyadic h < ε / 2 := by
    have ht : Filter.Tendsto (fun h : ℕ => 2 * dyadic h)
        Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hpow.const_mul (2 : ℝ)
    have he : (0 : ℝ) < ε / 2 := by linarith
    exact (tendsto_order.1 ht).2 _ he
  rcases Filter.eventually_atTop.1 hsmall with ⟨h, hh⟩
  have hfirst := hh h le_rfl
  have hinv : Filter.Tendsto
      (fun n : ℕ => (6 * (h : ℝ) + 9) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using ht.const_mul (6 * (h : ℝ) + 9)
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop,
      (6 * (h : ℝ) + 9) / (n : ℝ) < ε / 2 := by
    exact (tendsto_order.1 hinv).2 _ (by linarith)
  rcases Filter.eventually_atTop.1 hlarge with ⟨N, hN⟩
  refine ⟨max N 3, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans (le_max_right N 3) hn
  have hnN : N ≤ n := le_trans (le_max_left N 3) hn
  have hh2 := hN n hnN
  have hs := cycle_epsilon n h (by omega) (F n) ε (hl n hn3 h)
    (hu n hn3) hfirst hh2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The weighted extension: a bound on unweighted deficits controls nonnegative weights. -/
theorem weighted_deficit_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (δ weight : ι → ℝ) (a C : ℝ)
    (hδ : ∀ i ∈ I, 0 ≤ δ i)
    (hweight : ∀ i ∈ I, weight i ≤ a) (ha : 0 ≤ a)
    (hC : ∑ i ∈ I, δ i ≤ C) :
    (∑ i ∈ I, weight i * δ i) ≤ a * C := by
  calc
    _ ≤ ∑ i ∈ I, a * δ i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hweight i hi) (hδ i hi)
    _ = a * ∑ i ∈ I, δ i := by rw [Finset.mul_sum]
    _ ≤ a * C := mul_le_mul_of_nonneg_left hC ha

/-- One weighted incompatible class, including the conversion back to cut scores. -/
theorem weighted_class_cut_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (w weight : ι → ℝ) (a C : ℝ)
    (hweight : ∀ i ∈ I, 0 ≤ weight i)
    (hmax : ∀ i ∈ I, weight i ≤ a) (ha : 0 ≤ a)
    (hC : ∑ i ∈ I, cutDeficit (w i) ≤ C) :
    2 * (∑ i ∈ I, weight i) - a * C ≤ ∑ i ∈ I, weight i * w i := by
  have hd : ∀ i ∈ I, 0 ≤ cutDeficit (w i) := by
    intro i hi
    exact le_max_left _ _
  have hloss := weighted_deficit_bound I (fun i => cutDeficit (w i)) weight a C
    hd hmax ha hC
  have hpoint : ∑ i ∈ I, weight i * (2 - cutDeficit (w i)) ≤
      ∑ i ∈ I, weight i * w i := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (cut_ge_two_sub_deficit (w i)) (hweight i hi)
  have hid : (∑ i ∈ I, weight i * (2 - cutDeficit (w i))) =
      2 * (∑ i ∈ I, weight i) - ∑ i ∈ I, weight i * cutDeficit (w i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [hid] at hpoint
  linarith

/-- Corollary 7, for an explicit finite class decomposition of the cut score.
For graph metrics, the decomposition premise is the standard linearity identity
F_D(T)=2 Σ λ_S w_T(S), with each split listed in exactly one class. -/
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
  have hc : (∑ c ∈ K, (2 * (∑ i ∈ I c, weight i) - a c * C)) ≤
      ∑ c ∈ K, ∑ i ∈ I c, weight i * w i := by
    apply Finset.sum_le_sum
    intro c hc
    exact weighted_class_cut_bound (I c) w weight (a c) C (hweight c hc)
      (hmax c hc) (ha c hc) (hC c hc)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hc
  rw [hscore]
  nlinarith

end
end CycleBME
