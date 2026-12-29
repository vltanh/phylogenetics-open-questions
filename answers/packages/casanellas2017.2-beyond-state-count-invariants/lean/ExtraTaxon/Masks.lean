module

public import ExtraTaxon.Coloring

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {X S E : Type}

theorem block_shape (P : Setoid X) : hierarchy (blockTree P) := by
  refine ⟨fun x => ⟨.inl x,rfl⟩,?_,?_⟩
  · rintro (x|B)
    · exact ⟨x,rfl⟩
    · exact ⟨B.out,B.out_eq⟩
  · rintro (x|B) (y|C)
    · by_cases he : x = y
      · exact .inl (by rw [he])
      · exact .inr (.inr (Set.disjoint_singleton.mpr he))
    · by_cases he : Quotient.mk P x = C
      · exact .inl (Set.singleton_subset_iff.mpr he)
      · exact .inr (.inr (Set.disjoint_singleton_left.mpr he))
    · by_cases he : Quotient.mk P y = B
      · exact .inr (.inl (Set.singleton_subset_iff.mpr he))
      · exact .inr (.inr (Set.disjoint_singleton_right.mpr he))
    · by_cases he : B = C
      · exact .inl (by rw [he])
      · refine .inr (.inr (Set.disjoint_left.mpr ?_))
        intro x hx hy
        exact he (Eq.trans (Eq.symm hx) hy)

theorem block_partition (P : Setoid X) : cutPartition (blockTree P) (cutBlocks P) = P := by
  apply Setoid.ext
  intro x y
  constructor
  · intro h
    apply Quotient.exact
    have he := congrFun h (Sum.inr (Quotient.mk P y))
    exact (Iff.of_eq he).mpr ⟨rfl,rfl⟩ |>.2
  · intro h
    funext e
    cases e with
    | inl x => simp [cutBlocks]
    | inr B => simp [blockTree,Quotient.sound h]

variable [Fintype E]

theorem mask_total (p : E → ℝ) : ∑ g, maskWeight p g = 1 := by
  unfold maskWeight
  rw [← Fintype.prod_sum (fun e b => bernoulli (p e) b)]
  simp [bernoulli]

theorem mask_corner (g h : E → Bool) :
    maskWeight (deterministic g) h = if h = g then 1 else 0 := by
  by_cases he : h = g
  · subst h
    have hu (e : E) : bernoulli (deterministic g e) (g e) = 1 := by
      cases ht : g e <;> simp [bernoulli,deterministic,ht]
    simp [maskWeight,hu]
  · rw [ite_eq_right he]
    obtain ⟨e,ht⟩ := Function.ne_iff.mp he
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    cases hg : g e <;> cases hh : h e <;> simp [bernoulli,deterministic,hg,hh] at ht ⊢

theorem mask_blend (p : E → ℝ) (g : E → Bool) :
    ∑ a, maskWeight (blend p) a * maskWeight (gridPoint a) g = maskWeight p g := by
  have h (a : E → Bool) : maskWeight (blend p) a * maskWeight (gridPoint a) g =
      ∏ e, bernoulli (blend p e) (a e) * bernoulli (if a e then 2/3 else 1/3) (g e) :=
    (Finset.prod_mul_distrib ..).symm
  simp only [h]
  rw [← Fintype.prod_sum (fun e b => bernoulli (blend p e) b *
    bernoulli (if b then 2/3 else 1/3) (g e))]
  refine Finset.prod_congr rfl ?_
  intro e _
  cases he : g e <;> simp [bernoulli,blend] <;> ring

variable [Fintype X]

theorem cut_deterministic (π : S → ℝ) (A : E → Set X) (g : E → Bool) :
    cutLaw π A (deterministic g) = law π (cutPartition A g) := by
  simp [cutLaw,mask_corner,ite_smul]

theorem cut_interpolate (π : S → ℝ) (A : E → Set X) (p : E → ℝ) :
    cutLaw π A p = ∑ a, maskWeight (blend p) a • cutLaw π A (gridPoint a) := by
  simp only [cutLaw, Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [← Finset.sum_smul,mask_blend]

theorem cut_mem (π : S → ℝ) (A : E → Set X) (p : E → ℝ) :
    cutLaw π A p ∈ modelSpace X π := by
  apply Submodule.sum_mem
  intro g _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨cutPartition A g,rfl⟩)

/-- `lem:weights` Every cut mixture has unit mass for normalized weights. -/
theorem cut_total [Fintype S] (π : S → ℝ) (hs : ∑ s, π s = 1)
    (A : E → Set X) (p : E → ℝ) : ∑ χ, cutLaw π A p χ = 1 := by
  simp only [cutLaw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,law_total π hs,mul_one,mask_total]

omit [Fintype E] in
/-- `thm:grid` Interior cut probabilities recover each partition law by interpolation. -/
theorem grid_spans (π : S → ℝ) (P : Setoid X) :
    law π P = ∑ a, maskWeight (blend (deterministic (cutBlocks P))) a •
      cutLaw π (blockTree P) (gridPoint a) := by
  have hh := cut_interpolate π (blockTree P) (deterministic (cutBlocks P))
  rw [cut_deterministic,block_partition] at hh
  convert hh using 2
  congr 1
  exact Subsingleton.elim _ _

omit [Fintype E] in
/-- `thm:grid` The all-tree tests are exactly the annihilators of the partition columns. -/
theorem test_iff (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) :
    modelTest π L ↔ ∀ P, L (law π P) = 0 := by
  constructor
  · intro h P
    have he (a : X ⊕ Quotient P → Bool) : L (cutLaw π (blockTree P) (gridPoint a)) = 0 := by
      apply h _ _ (block_shape P)
      intro e
      unfold gridPoint
      split <;> norm_num
    rw [grid_spans π P,map_sum]
    exact Finset.sum_eq_zero (fun a _ => by rw [map_smul,he a,smul_zero])
  · intro h E _ A _ p _
    rw [cutLaw,map_sum]
    exact Finset.sum_eq_zero (fun g _ => by rw [map_smul,h,smul_zero])

end ExtraTaxon
