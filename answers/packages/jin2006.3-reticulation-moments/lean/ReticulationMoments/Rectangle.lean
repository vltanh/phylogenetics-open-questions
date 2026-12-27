module

public import ReticulationMoments.Terms

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

variable [Fintype R] [DecidableEq R] [Fintype I]

def monoTerm (a : R → ℕ) (g : Point R) : ℝ := ∏ r, (g r : ℝ) ^ a r

def picked (m : Model R I X) (u : ∀ i, Mask m i) (r : R) (i : I) : Prop :=
  ∃ h : r ∈ m.scope i, u i ⟨r,h⟩ = true

def powers (m : Model R I X) (u : ∀ i, Mask m i) (r : R) : ℕ := by
  classical
  exact (univ.filter (picked m u r)).card

omit [Fintype R] in
lemma powers_le (m : Model R I X) (u : ∀ i, Mask m i) (r : R) :
    powers m u r ≤ degree m r := by
  classical
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.choose⟩

omit [Fintype R] in
lemma realize_powers (m : Model R I X) (a : R → ℕ) (ha : ∀ r, a r ≤ degree m r) :
    ∃ u, powers m u = a := by
  classical
  unfold degree at ha
  choose sets sub count using fun r => exists_subset_card_eq (ha r)
  refine ⟨fun i r => decide (i ∈ sets r.val),?_⟩
  funext r
  unfold powers
  rw [← count r]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,picked,decide_eq_true_eq]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨(mem_filter.mp (sub r h)).2,h⟩⟩

omit [DecidableEq R] in
lemma assemble (m : Model R I X) (u : ∀ i, Mask m i) (g : Point R) :
    (∏ i, basis m i (u i) g) = monoTerm (powers m u) g := by
  classical
  have h (i : I) :
      basis m i (u i) g = ∏ r, if picked m u r i then (g r : ℝ) else 1 := by
    let f (r : R) := if picked m u r i then (g r : ℝ) else 1
    have eq : (∏ r, f r) = ∏ r ∈ m.scope i, f r := by
      refine (prod_subset (subset_univ _) ?_).symm
      intro r _ nr
      simp [f, picked,nr]
    refine Eq.trans ?_ eq.symm
    rw [prod_subtype (m.scope i) (fun _ => Iff.rfl)]
    apply prod_congr rfl
    intro r _
    simp [f,picked,oneBit,r.property]
  simp_rw [h]
  rw [prod_comm]
  unfold monoTerm
  apply prod_congr rfl
  intro r _
  rw [← prod_filter,prod_const]
  rfl

open scoped Classical

lemma observation_expansion (m : Model R I X) (x : ∀ i, X i) :
    ∃ w : (∀ i, Mask m i) → ℝ, ∀ g, observation m x g =
      ∑ u, w u * monoTerm (powers m u) g := by
  classical
  choose c hc using fun i => site_expansion m i (x i)
  refine ⟨fun u => ∏ i, c i (u i),?_⟩
  intro g
  simp_rw [observation,hc]
  rw [Fintype.prod_sum]
  simp_rw [prod_mul_distrib,assemble]

lemma recovery_expansion [∀ i, Fintype (X i)] (m : Model R I X) (left : hasLeftInverse m)
    (a : R → ℕ) (ha : ∀ r, a r ≤ degree m r) :
    ∃ w : (∀ i, X i) → ℝ, ∀ g, monoTerm a g = ∑ x, w x * observation m x g := by
  classical
  obtain ⟨u,rfl⟩ := realize_powers m a ha
  choose c hc using fun i => decode_site m left i (u i)
  refine ⟨fun x => ∏ i, c i (x i),?_⟩
  intro g
  rw [← assemble]
  simp_rw [hc]
  rw [Fintype.prod_sum]
  simp_rw [prod_mul_distrib,observation]

omit [Fintype I] [DecidableEq R] in
lemma mono_continuous (a : R → ℕ) : Continuous (monoTerm a) := by
  unfold monoTerm
  fun_prop

lemma obs_continuous (m : Model R I X) (x : ∀ i, X i) : Continuous (observation m x) := by
  obtain ⟨w,h⟩ := observation_expansion m x
  rw [funext h]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (mono_continuous _)

end

end ReticulationMoments.Proof
