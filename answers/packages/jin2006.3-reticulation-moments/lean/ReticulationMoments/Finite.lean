module

public import ReticulationMoments.Gaussian

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

open Polynomial

variable (ν : ProbabilityMeasure Probability)

lemma finite_zero_set {d : ℕ} (c : Coeff (d+1)) (ne : c ≠ 0) :
    ∃ s : Finset Probability, s.card ≤ d ∧ ∀ t, polyVal c t = 0 → t ∈ s := by
  classical
  let p : ℝ[X] := ∑ i : Fin (d+1), monomial i.val (c i)
  have ev (t : Probability) : p.eval (t:ℝ) = polyVal c t := by
    simp only [p,eval_finsetSum,eval_monomial,polyVal]
  have hp : p ≠ 0 := by
    obtain ⟨t,ht⟩ := poly_nonzero c ne
    intro z
    rw [← ev,z,eval_zero] at ht
    exact ht rfl
  have deg : p.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
    exact Nat.le_of_lt_succ i.isLt
  let U := {t : Probability | polyVal c t = 0}
  have hm : Set.MapsTo Subtype.val U (↑p.roots.toFinset : Set ℝ) := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ((ev x).trans hx))
  have fin : U.Finite := Set.Finite.of_injOn hm Subtype.val_injective.injOn (finite_toSet _)
  refine ⟨fin.toFinset, ?_,fun t h => fin.mem_toFinset.mpr h⟩
  refine le_trans ?_ ((Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans deg))
  exact card_le_card_of_injOn Subtype.val
    (fun x hx => hm (fin.mem_toFinset.mp hx)) Subtype.val_injective.injOn

lemma singular_support {d : ℕ} (c : Coeff (d+1)) (ne : c ≠ 0)
    (small : gram ν 0 c c ≤ 0) :
    ∃ s : Finset Probability, s.card ≤ d ∧ ∀ᵐ t ∂(ν : Measure Probability), t ∈ s := by
  obtain ⟨s,card,roots⟩ := finite_zero_set c ne
  refine ⟨s,card,?_⟩
  have nn : 0 ≤ integrand 0 c c := fun x =>
    mul_nonneg (pow_nonneg x.property.1 _) (mul_self_nonneg _)
  have h := (integral_eq_zero_iff_of_nonneg nn (integrand_int ν 0 c c)).mp
    (le_antisymm small (integral_nonneg nn))
  filter_upwards [h] with t ht
  apply roots
  simpa [integrand] using ht

lemma finite_rule (s : Finset Probability)
    (support : ∀ᵐ t ∂(ν : Measure Probability), t ∈ s) :
    ∃ (n : ℕ) (node : Fin n → Probability) (w : Fin n → ℝ),
      0 < n ∧ n ≤ s.card ∧ Function.Injective node ∧ (∀ i, 0 < w i) ∧
      (∑ i, w i) = 1 ∧ ∀ k, marginalMoment ν k = ∑ i, w i * (node i : ℝ)^k := by
  classical
  let wt := fun t : Probability => (ν : Measure Probability).real {t}
  let u := s.filter (fun x => 0 < wt x)
  let node := fun i : Fin u.card => (u.equivFin.symm i).val
  let w := fun i => wt (node i)
  have rule (k : ℕ) : marginalMoment ν k = ∑ i, w i * (node i : ℝ)^k := by
    let f := fun t : Probability => (t:ℝ)^k
    have h : ∀ᵐ t ∂(ν : Measure Probability), t ∉ (↑s : Set Probability) → f t = 0 := by
      filter_upwards [support] with t ht
      exact fun no => False.elim (no ht)
    change (∫ t, f t ∂(ν : Measure Probability)) = _
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero h,
      setIntegral_finset (f := f) s (compact_int ν (continuous_subtypeVal.pow k)).integrableOn]
    change ∑ x ∈ s, wt x * f x = _
    have red : ∑ x ∈ u, wt x * f x = ∑ x ∈ s, wt x * f x := by
      refine sum_subset (filter_subset _ _) ?_
      intro x hx nx
      have z : wt x = 0 := le_antisymm
        (le_of_not_gt fun pos => nx (mem_filter.mpr ⟨hx,pos⟩)) measureReal_nonneg
      rw [z, zero_mul]
    rw [← red,sum_subtype u (fun _ => Iff.rfl)]
    exact (u.equivFin.symm.sum_comp (fun t : ↥u => wt t.val * f t.val)).symm
  have mass : ∑ i, w i = 1 := by simpa [marginalMoment] using (rule 0).symm
  have pos : 0 < u.card := by
    by_contra! bad
    have emp : IsEmpty (Fin u.card) := ⟨fun i => (Nat.not_lt_of_le bad) (Nat.zero_lt_of_lt i.isLt)⟩
    simp at mass
  exact ⟨_,node,w,pos,card_filter_le _ _,Subtype.val_injective.comp u.equivFin.symm.injective,
    fun i => (mem_filter.mp (u.equivFin.symm i).property).2,mass,rule⟩

theorem univariate (d : ℕ) :
    ∃ (n : ℕ) (node : Fin n → Probability) (w : Fin n → ℝ),
      0 < n ∧ n ≤ d+1 ∧ Function.Injective node ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ k : ℕ, k ≤ 2*d+1 → marginalMoment ν k = ∑ i, w i * (node i : ℝ)^k := by
  by_cases pd : ∀ c : Coeff (d+1), c ≠ 0 → 0 < gram ν 0 c c
  · obtain ⟨t,w,h⟩ := gaussian ν d pd
    exact ⟨d+1,t,w,Nat.succ_pos _,le_rfl,h⟩
  push Not at pd
  obtain ⟨c,ne,small⟩ := pd
  obtain ⟨s,card,hs⟩ := singular_support ν c ne small
  obtain ⟨n,t,w,b,h,i,p,m,r⟩ := finite_rule ν s hs
  exact ⟨n,t,w,b,by omega,i,p,m,fun k _ => r k⟩

end

end ReticulationMoments.Proof
