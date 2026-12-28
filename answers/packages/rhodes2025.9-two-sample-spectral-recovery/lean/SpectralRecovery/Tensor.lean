module

public import SpectralRecovery.TensorData
public import SpectralRecovery.Spectrum

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

variable {ι R S U : Type*} [Fintype ι] [Fintype R] [Fintype S]

private def lump (x c : R → ℝ) (u : ℝ) := ∑ r, if x r = u then c r else 0

private lemma group (x c : R → ℝ) (T : Finset ℝ)
    (h : ∀ r, x r ∈ T) (f : ℝ → ℝ) :
    ∑ t : T, lump x c t * f t = ∑ r, c r * f (x r) := by
  refine (T.sum_attach (fun t => lump x c t * f t)).trans ?_
  unfold lump
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq _ _ (fun t => c r * f t)]
  simp [h]

private lemma probe (x c : R → ℝ) (y d : S → ℝ) (t : ℝ)
    (T : Finset ℝ) (hx : ∀ r, x r ∈ T) (hy : ∀ s, y s ∈ T)
    (φ : ℝ → U → ℝ) (A : Set U)
    (ind : ∀ z : T → ℝ, (∀ u ∈ A, ∑ v : T, z v * φ v u = 0) → z = 0)
    (eq : ∀ u ∈ A, ∑ r, c r * φ (x r) u = ∑ s, d s * φ (y s) u) :
    lump x c t = lump y d t := by
  by_cases ht : t ∈ T
  · have h := ind (fun v => lump x c v - lump y d v) (by
      intro u hu
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [group x c T hx (fun r => φ r u), group y d T hy (fun r => φ r u), eq u hu, sub_self])
    exact sub_eq_zero.mp (congrFun h ⟨t,ht⟩)
  · have a : ∀ r, x r ≠ t := fun r e => ht (e ▸ hx r)
    have b : ∀ r, y r ≠ t := fun r e => ht (e ▸ hy r)
    simp [lump,a,b]

private def mixed (u : ι → ℝ) (s : Finset ι) (φ : ι → ℝ → U → ℝ) (t : ι → U) :=
  fun i r => if i ∈ s then (if r = u i then 1 else 0) else φ i r (t i)

private lemma replaced (x : R → ι → ℝ) (c : R → ℝ)
    (u : ι → ℝ) (s : Finset ι) (φ : ι → ℝ → U → ℝ) (t : ι → U)
    (i : ι) (hi : i ∉ s) (w : U) :
    transform x c (mixed u s φ (Function.update t i w)) =
      ∑ r, (c r * ∏ j ∈ univ.erase i, mixed u s φ t j (x r j)) * φ i (x r i) w := by
  apply sum_congr rfl
  intro r _
  rw [← prod_erase_mul _ _ (mem_univ i), ← mul_assoc]
  congr 1
  · congr 1
    apply prod_congr rfl
    intro j hj
    simp [mixed,Function.update_of_ne (mem_erase.mp hj).1]
  · simp [mixed,hi]

private lemma selected (x : R → ι → ℝ) (c : R → ℝ)
    (u : ι → ℝ) (s : Finset ι) (φ : ι → ℝ → U → ℝ) (t : ι → U) (i : ι) :
    transform x c (mixed u (insert i s) φ t) =
      lump (fun r => x r i)
        (fun r => c r * ∏ j ∈ univ.erase i, mixed u s φ t j (x r j)) (u i) := by
  apply sum_congr rfl
  intro r _
  rw [← prod_erase_mul _ _ (mem_univ i), ← mul_assoc]
  have e : (∏ j ∈ univ.erase i, mixed u (insert i s) φ t j (x r j)) =
      ∏ j ∈ univ.erase i, mixed u s φ t j (x r j) := by
    apply prod_congr rfl
    intro j hj
    simp [mixed,(mem_erase.mp hj).1]
  rw [e]
  simp [mixed, mul_ite]

private lemma separate (x : R → ι → ℝ) (c : R → ℝ)
    (y : S → ι → ℝ) (d : S → ℝ) (u : ι → ℝ)
    (T : ι → Finset ℝ) (hx : ∀ i r, x r i ∈ T i) (hy : ∀ i r, y r i ∈ T i)
    (φ : ι → ℝ → U → ℝ) (A : ι → Set U) (sample : ι → U) (hs : ∀ i, sample i ∈ A i)
    (ind : ∀ i, ∀ z : ↥(T i) → ℝ, (∀ w ∈ A i, ∑ v : ↥(T i), z v * φ i v w = 0) → z = 0)
    (eq : ∀ t : ι → U, (∀ i, t i ∈ A i) → transform x c (fun i r => φ i r (t i)) =
      transform y d (fun i r => φ i r (t i))) :
    coefficient x c u = coefficient y d u := by
  have h (s : Finset ι) (t : ι → U) (ht : ∀ i, t i ∈ A i) :
      transform x c (mixed u s φ t) = transform y d (mixed u s φ t) := by
    induction s using Finset.induction_on generalizing t with
    | empty => unfold mixed; simpa using eq t ht
    | @insert i s hi ih =>
      rw [selected,selected]
      apply probe _ _ _ _ _ (T i) (hx i) (hy i) (φ i) (A i) (ind i)
      intro w hw
      rw [← replaced x c u s φ t i hi w, ← replaced y d u s φ t i hi w]
      apply ih
      intro j
      by_cases e : j = i
      · subst j
        simpa using hw
      · simpa [Function.update_of_ne e] using ht j
  simpa [coefficient, transform, mixed, prod_ite_zero, mul_ite, funext_iff] using
    h univ sample hs

open MeasureTheory

private lemma from_box (x : R → ι → ℝ) (c : R → ℝ)
    (y : S → ι → ℝ) (d : S → ℝ) (a b : ι → ℝ)
    (h : BoxLaw a b (density x c) (density y d)) :
    ∀ t, Box a b t → density x c t = density y d t := by
  let O := {t | Box a b t}
  have hop : IsOpen O := by
    unfold O Box
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  have sub : O ⊆ Set.Icc a b := fun _ ht =>
    ⟨fun i => (ht i).1.le,fun i => (ht i).2.le⟩
  have fx : Continuous (density x c) := by unfold density transform; fun_prop
  have fy : Continuous (density y d) := by unfold density transform; fun_prop
  have ae : density x c =ᵐ[volume.restrict O] density y d :=
    Integrable.ae_eq_of_forall_setIntegral_eq _ _ (fx.integrableOn_Icc.mono_set sub)
      (fy.integrableOn_Icc.mono_set sub) (fun s hs _ => h s hs)
  exact fun _ ht => Measure.eqOn_open_of_ae_eq ae hop fx.continuousOn fy.continuousOn ht

/-- `lem:tensor` Exponential densities on an open box determine the grouped mass of every slope vector. -/
theorem box_coefficients (x : R → ι → ℝ) (c : R → ℝ)
    (y : S → ι → ℝ) (d : S → ℝ) (u a b : ι → ℝ) (hle : ∀ i, a i < b i)
    (h : BoxLaw a b (density x c) (density y d)) :
    coefficient x c u = coefficient y d u := by
  have eq := from_box x c y d a b h
  let T : ι → Finset ℝ := fun i => univ.image (fun r => x r i) ∪ univ.image (fun s => y s i)
  apply separate x c y d u T (fun i r => mem_union_left _ (mem_image_of_mem _ (mem_univ r)))
    (fun i s => mem_union_right _ (mem_image_of_mem _ (mem_univ s)))
    (fun _ r t => Real.exp (-r*t)) (fun i => Set.Ioo (a i) (b i)) (fun i => (a i+b i)/2)
    (fun i => ⟨by linarith [hle i], by linarith [hle i]⟩) _ eq
  intro i z hz
  apply finite_exp_coefficients_unique_fintype (fun v : T i => -(v:ℝ)) z _ (hle i) hz
  intro v w h
  exact Subtype.ext (neg_injective h)


private lemma power_unique (T : Finset ℝ) (K : ℕ) (hk : T.card ≤ K)
    (c : T → ℝ) (h : ∀ n : ℕ, n < K → ∑ t : T, c t * (t:ℝ)^n = 0) :
    c = 0 := by
  let e := Fintype.equivFin ↥T
  have he : (fun j => c (e.symm j)) = 0 := by
    apply finite_power_coefficients_unique (fun j => (e.symm j).val) _
      (Subtype.val_injective.comp e.symm.injective)
    intro j
    refine (e.symm.sum_comp (fun t => c t * (t:ℝ) ^ j.val)).trans (h j.val ?_)
    exact lt_of_lt_of_le j.isLt (by simpa using hk)
  funext t
  simpa using congrFun he (e t)

/-- `lem:tensor` A tensor of consecutive powers determines the mass of each node vector. -/
theorem power_coefficients (x : R → ι → ℝ) (c : R → ℝ)
    (y : S → ι → ℝ) (d : S → ℝ) (u : ι → ℝ) (K : ℕ) (hk : 0 < K)
    (bound : ∀ i, (univ.image (fun r => x r i) ∪ univ.image (fun s => y s i)).card ≤ K)
    (eq : ∀ t : ι → ℕ, (∀ i, t i < K) → powers x c t = powers y d t) :
    coefficient x c u = coefficient y d u := by
  let T : ι → Finset ℝ := fun i => univ.image (fun r => x r i) ∪ univ.image (fun s => y s i)
  exact separate x c y d u T (fun i r => mem_union_left _ (mem_image_of_mem _ (mem_univ r)))
    (fun i s => mem_union_right _ (mem_image_of_mem _ (mem_univ s)))
    (fun _ r n => r^n) (fun _ => Set.Iio K) (fun _ => 0) (fun _ => hk)
    (fun i => power_unique (T i) K (bound i)) eq

end
end SpectralRecovery.Packets
