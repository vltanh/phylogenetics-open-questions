module

public import Bicomb.SignedJoin

@[expose] public noncomputable section

namespace Bicomb.Lift
open scoped Classical
open GroupElimination (fac_pos)

variable {p q : Law} {x a b c : Labels} {t u : Hierarchy}

/-- A consistent signed perturbation with a uniform bound relative to Yule mass. -/
structure Tilt (p : Law) : Prop where
  vanishes : ∀ x h, ¬ Binary x h → p x h = 0
  exch : Exchangeable p
  tip : ∀ {x t}, Binary x t → ∀ {i : ℕ}, i ∉ x → cut p {i} x t = p x t
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ {x t}, Binary x t → |p x t| ≤ M * yuleLaw x t

theorem yule_strict : FullSupport yuleLaw := by
  apply yule_kernel.full_support yule_probability
  intro i j
  change 0 < 6 * GroupElimination.fac (i+1) * GroupElimination.fac (j+1) /
    GroupElimination.fac (i+j+3)
  exact div_pos (mul_pos (mul_pos (by norm_num) (fac_pos _)) (fac_pos _)) (fac_pos _)

theorem yule_tilt : Tilt yuleLaw := by
  refine ⟨yule_grounded.2,yule_exchangeable,?_,1,zero_le_one,fun h => ?_⟩
  · intro x t ht i hi
    rw [cut_prob yule_probability ht (Finset.disjoint_singleton_right.mpr hi),
      extension_tip yule_probability yule_sampling (Shape.tips ht) hi]
  · rw [abs_of_pos (yule_strict h),one_mul]

theorem Tilt.linear (hp : Tilt p) (hq : Tilt q) (a b : ℝ) :
    Tilt (fun x t => a * p x t + b * q x t) := by
  refine ⟨fun x t h => ?_,fun x hx t σ => ?_,fun {x t} ht {i} hi => ?_,?_⟩
  · rw [hp.vanishes x t h,hq.vanishes x t h,mul_zero,mul_zero,add_zero]
  · rw [hp.exch _ hx,hq.exch _ hx]
  · rw [cut_add (fun x t => a * p x t) (fun x t => b * q x t),cut_mul,cut_mul,
      hp.tip ht hi,hq.tip ht hi]
  obtain ⟨M,hM,h⟩ := hp.bound
  obtain ⟨N,hN,g⟩ := hq.bound
  refine ⟨|a| * M + |b| * N,by positivity,fun ht => ?_⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h ht) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (g ht) (abs_nonneg _))

theorem zero_tilt : Tilt (fun _ _ => 0) := by
  simpa using yule_tilt.linear yule_tilt 0 0

def unit (p : Law) : ℝ := p {0} {{0}}

theorem Tilt.unit_leaf (hp : Tilt p) (i : ℕ) : p {i} {{i}} = unit p := by
  simpa [unit] using hp.exch {0} (Finset.singleton_nonempty _) {{0}} (Equiv.swap 0 i)

theorem Tilt.total_eq (hp : Tilt p) (hx : x.Nonempty) : total p x = unit p := by
  unfold total
  induction x using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hx).elim
  | @insert i s hi ih =>
    by_cases hs : s.Nonempty
    · rw [trees_insert hs hi,← ih hs]
      refine Finset.sum_congr rfl fun t ht => ?_
      have h := hp.tip (mem_trees.mp ht) hi
      rw [cut, trees_singleton,Finset.sum_singleton] at h
      rwa [show insert i s = s ∪ {i} by simp]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      change ∑ h ∈ trees {i}, p {i} h = unit p
      rw [trees_singleton,Finset.sum_singleton,hp.unit_leaf]

theorem Tilt.probability (hp : Tilt p) (hu : unit p = 1)
    (hf : FullSupport p) : ProbabilityLaw p := by
  intro x hx
  refine ⟨fun t => ?_,hp.vanishes x,?_⟩
  · by_cases ht : Binary x t
    · exact (hf ht).le
    rw [hp.vanishes x t ht]
  rw [mass_as_sum (hp.vanishes x)]
  simpa [total] using (hp.total_eq hx).trans hu

theorem Tilt.sampling (hp : Tilt p) (hn : ProbabilityLaw p) : SamplingConsistent p := by
  refine sampling_from_singleton hn fun x c hc hcx => ?_
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
  refine (elimination_of_joint hn (Finset.singleton_nonempty i) hcx one_pos ?_).2
  intro t ht
  rw [one_mul]
  have h := hp.tip ht (i := i) (by simp)
  rwa [cut_prob hn ht Finset.sdiff_disjoint,extensionMass,Finset.sdiff_union_of_subset hcx.1] at h

theorem Tilt.perturb (hp : Tilt p) (hz : unit p = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| < δ →
      let q : Law := fun x t => yuleLaw x t + r * p x t
      ProbabilityLaw q ∧ Exchangeable q ∧ SamplingConsistent q ∧ FullSupport q := by
  obtain ⟨M,hM,h⟩ := hp.bound
  refine ⟨1/(M+1),by positivity,fun r hr => ?_⟩
  let q : Law := fun x t => yuleLaw x t + r * p x t
  have hq : Tilt q := by simpa [q] using yule_tilt.linear hp 1 r
  have hu : unit q = 1 := by
    rw [show unit q = unit yuleLaw + r * unit p from rfl,hz,mul_zero,add_zero]
    exact leaf_mass yule_probability 0
  have hf : FullSupport q := by
    intro x t ht
    have h₁ := (lt_div_iff₀ (show 0 < M+1 by positivity)).mp hr
    have h₂ : |r| * M < 1 := by linarith [abs_nonneg r]
    have h₃ : |r * p x t| < yuleLaw x t := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (h ht) (abs_nonneg r)).trans_lt
        (by rw [← mul_assoc]; exact mul_lt_of_lt_one_left (yule_strict ht) h₂)
    change 0 < yuleLaw x t + r * p x t
    linarith [(abs_lt.mp h₃).1]
  have he := hq.probability hu hf
  exact ⟨he,hq.exch,hq.sampling he,hf⟩

end Bicomb.Lift
