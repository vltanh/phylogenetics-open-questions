import CladeSummary.Trees

namespace CladeSummary

noncomputable section

theorem tail_mem (r x : ℕ) : x ∈ (tail r).leaves ↔ 3 ≤ x ∧ x ≤ r + 3 := by
  induction r with
  | zero => simp [tail, Tree.leaves] <;> omega
  | succ r ih =>
      simp only [tail, Tree.leaves, Finset.mem_union, Finset.mem_singleton, ih]
      omega

theorem tail_valid (r : ℕ) : (tail r).Valid := by
  induction r with
  | zero => trivial
  | succ r ih =>
      refine ⟨ih, trivial, ?_⟩
      simp only [Tree.leaves, Finset.disjoint_singleton_right, tail_mem]
      omega

theorem positive_leaves (r : ℕ) (k : Fin 3) :
    (positiveGadget r k).leaves = Finset.range (r + 4) := by
  fin_cases k <;> ext x <;>
    simp [positiveGadget, Tree.leaves, tail_mem, Finset.mem_range] <;> omega

theorem negative_leaves (r : ℕ) (k : Fin 3) :
    (negativeGadget r k).leaves = Finset.range (r + 4) := by
  fin_cases k <;> ext x <;>
    simp [negativeGadget, Tree.leaves, tail_mem, Finset.mem_range] <;> omega

theorem positive_valid (r : ℕ) (k : Fin 3) : (positiveGadget r k).Valid := by
  fin_cases k <;>
    simp [positiveGadget, Tree.Valid, Tree.leaves, tail_valid,
      Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, tail_mem] <;> omega

theorem negative_valid (r : ℕ) (k : Fin 3) : (negativeGadget r k).Valid := by
  fin_cases k <;>
    simp [negativeGadget, Tree.Valid, Tree.leaves, tail_valid,
      Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_singleton_left, Finset.disjoint_singleton_right, tail_mem] <;> omega

theorem positive_depths (r : ℕ) (k : Fin 3) :
    (positiveGadget r k).mrcaDepth 0 1 = ![2, 0, 0] k := by
  fin_cases k <;> simp [positiveGadget, Tree.mrcaDepth, Tree.leaves, tail_mem]

theorem negative_depths (r : ℕ) (k : Fin 3) :
    (negativeGadget r k).mrcaDepth 0 1 = ![1, 0, 1] k := by
  fin_cases k <;> simp [negativeGadget, Tree.mrcaDepth, Tree.leaves, tail_mem]

/-- The six literal trees cancel every clade feature, not merely a selected list. -/
theorem gadget_balance (r : ℕ) (f : Finset ℕ → ℝ) :
    (∑ k : Fin 3, (positiveGadget r k).cladeSum f) =
      ∑ k : Fin 3, (negativeGadget r k).cladeSum f := by
  simp [positiveGadget, negativeGadget, Fin.sum_univ_succ,
    Tree.cladeSum, Tree.leaves, Finset.union_assoc,
    Finset.union_comm, Finset.union_left_comm, Finset.insert_comm] <;> ring

theorem wrap_mem (start d : ℕ) (T : Tree) (x : ℕ) :
    x ∈ (wrap start d T).leaves ↔
      x ∈ T.leaves ∨ (start ≤ x ∧ x < start + d) := by
  induction d with
  | zero => simp [wrap]
  | succ d ih =>
      simp only [wrap, Tree.leaves, Finset.mem_union, Finset.mem_singleton]
      rw [ih]
      by_cases hx : x ∈ T.leaves <;> simp [hx] <;> omega

theorem wrap_leaves_range (start d : ℕ) (T : Tree)
    (hT : T.leaves = Finset.range start) :
    (wrap start d T).leaves = Finset.range (start + d) := by
  ext x
  simp only [wrap_mem, hT, Finset.mem_range]
  omega

theorem wrap_valid (start d : ℕ) (T : Tree) (hT : T.Valid)
    (hsmall : ∀ x ∈ T.leaves, x < start) : (wrap start d T).Valid := by
  induction d with
  | zero => exact hT
  | succ d ih =>
      refine ⟨trivial, ih, ?_⟩
      simp only [Tree.leaves, Finset.disjoint_singleton_left]
      rw [wrap_mem]
      rintro (h | h)
      · have hh := hsmall _ h
        omega
      · omega

theorem wrap_depth (start d : ℕ) (T : Tree) (i j : ℕ)
    (hij : i ≠ j) (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) :
    (wrap start d T).mrcaDepth i j = d + T.mrcaDepth i j := by
  induction d with
  | zero => simp [wrap]
  | succ d ih =>
      have hl : ¬ (i ∈ (Tree.tip (start + d)).leaves ∧
          j ∈ (Tree.tip (start + d)).leaves) := by
        simp only [Tree.leaves, Finset.mem_singleton]
        rintro ⟨hi', hj'⟩
        exact hij (hi'.trans hj'.symm)
      have hr : i ∈ (wrap start d T).leaves ∧ j ∈ (wrap start d T).leaves := by
        constructor
        · exact (wrap_mem start d T i).mpr (Or.inl hi)
        · exact (wrap_mem start d T j).mpr (Or.inl hj)
      simp only [wrap, Tree.mrcaDepth, if_neg hl, if_pos hr, ih]
      omega

theorem wrapped_positive_valid (d r : ℕ) (k : Fin 3) :
    (wrap (r + 4) d (positiveGadget r k)).Valid := by
  apply wrap_valid _ _ _ (positive_valid r k)
  intro x hx
  simpa [positive_leaves, Finset.mem_range] using hx

theorem wrapped_negative_valid (d r : ℕ) (k : Fin 3) :
    (wrap (r + 4) d (negativeGadget r k)).Valid := by
  apply wrap_valid _ _ _ (negative_valid r k)
  intro x hx
  simpa [negative_leaves, Finset.mem_range] using hx

theorem wrapped_positive_depths (d r : ℕ) (k : Fin 3) :
    (wrap (r + 4) d (positiveGadget r k)).mrcaDepth 0 1 = ![d+2, d, d] k := by
  have h0 : 0 ∈ (positiveGadget r k).leaves := by rw [positive_leaves]; simp
  have h1 : 1 ∈ (positiveGadget r k).leaves := by rw [positive_leaves]; simp <;> omega
  rw [wrap_depth _ _ _ 0 1 (by decide) h0 h1, positive_depths]
  fin_cases k <;> simp

theorem wrapped_negative_depths (d r : ℕ) (k : Fin 3) :
    (wrap (r + 4) d (negativeGadget r k)).mrcaDepth 0 1 = ![d+1, d, d+1] k := by
  have h0 : 0 ∈ (negativeGadget r k).leaves := by rw [negative_leaves]; simp
  have h1 : 1 ∈ (negativeGadget r k).leaves := by rw [negative_leaves]; simp <;> omega
  rw [wrap_depth _ _ _ 0 1 (by decide) h0 h1, negative_depths]
  fin_cases k <;> simp

theorem wrapped_gadget_balance (d r : ℕ) (f : Finset ℕ → ℝ) :
    (∑ k : Fin 3, (wrap (r + 4) d (positiveGadget r k)).cladeSum f) =
      ∑ k : Fin 3, (wrap (r + 4) d (negativeGadget r k)).cladeSum f := by
  induction d with
  | zero => exact gadget_balance r f
  | succ d ih =>
      let c := f ({r + 4 + d} ∪ Finset.range (r + 4 + d)) + f {r + 4 + d}
      have hp (k : Fin 3) :
          (wrap (r + 4) (d + 1) (positiveGadget r k)).cladeSum f =
            c + (wrap (r + 4) d (positiveGadget r k)).cladeSum f := by
        simp only [wrap, Tree.cladeSum, Tree.leaves,
          wrap_leaves_range _ _ _ (positive_leaves r k)]
        rfl
      have hn (k : Fin 3) :
          (wrap (r + 4) (d + 1) (negativeGadget r k)).cladeSum f =
            c + (wrap (r + 4) d (negativeGadget r k)).cladeSum f := by
        simp only [wrap, Tree.cladeSum, Tree.leaves,
          wrap_leaves_range _ _ _ (negative_leaves r k)]
        rfl
      simp_rw [hp, hn]
      simp only [Finset.sum_add_distrib, ih]

theorem uniformThree_law (trees : Fin 3 → Tree) : IsLaw (uniformThree trees) := by
  change (∀ k : Fin 3, 0 ≤ (1 / 3 : ℝ)) ∧ (∑ _ : Fin 3, (1 / 3 : ℝ)) = 1
  constructor
  · intro k; norm_num
  · norm_num

theorem positive_complete (d r : ℕ) : Complete (d + r + 4) (positiveLaw d r) := by
  intro k
  constructor
  · exact wrapped_positive_valid d r k
  · simpa [positiveLaw, uniformThree, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using wrap_leaves_range (r + 4) d _ (positive_leaves r k)

theorem negative_complete (d r : ℕ) : Complete (d + r + 4) (negativeLaw d r) := by
  intro k
  constructor
  · exact wrapped_negative_valid d r k
  · simpa [negativeLaw, uniformThree, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using wrap_leaves_range (r + 4) d _ (negative_leaves r k)

/-- Equal marginal clade probabilities for two genuine three-locus samples. -/
theorem witness_same_clades (d r : ℕ) (C : Finset ℕ) :
    cladeProbability (positiveLaw d r) C = cladeProbability (negativeLaw d r) C := by
  have h := wrapped_gadget_balance d r (fun D => ind (D = C))
  have hp (k : Fin 3) := cladeSum_indicator _ (wrapped_positive_valid d r k) C
  have hn (k : Fin 3) := cladeSum_indicator _ (wrapped_negative_valid d r k) C
  simp_rw [hp, hn] at h
  change (∑ k : Fin 3, (1 / 3 : ℝ) *
    cladeIndicator (wrap (r + 4) d (positiveGadget r k)) C) =
      ∑ k : Fin 3, (1 / 3 : ℝ) *
        cladeIndicator (wrap (r + 4) d (negativeGadget r k)) C
  rw [← Finset.mul_sum, ← Finset.mul_sum, h]

theorem witness_depth_gap (f : ℕ → ℝ) (d r : ℕ) :
    depthMean (positiveLaw d r) 0 1 f - depthMean (negativeLaw d r) 0 1 f =
      curvature f d / 3 := by
  change (∑ k : Fin 3, (1 / 3 : ℝ) * f ((wrap (r + 4) d (positiveGadget r k)).mrcaDepth 0 1)) -
    (∑ k : Fin 3, (1 / 3 : ℝ) * f ((wrap (r + 4) d (negativeGadget r k)).mrcaDepth 0 1)) = _
  simp [wrapped_positive_depths, wrapped_negative_depths, Fin.sum_univ_succ, curvature] <;> ring

theorem witness_star_gap (a : ℕ → ℝ) (d r : ℕ) :
    starDistance a (positiveLaw d r) 0 1 - starDistance a (negativeLaw d r) 0 1 =
      (2 / 3 : ℝ) * curvature a d := by
  unfold starDistance
  have h := witness_depth_gap a d r
  linarith

end

end CladeSummary
