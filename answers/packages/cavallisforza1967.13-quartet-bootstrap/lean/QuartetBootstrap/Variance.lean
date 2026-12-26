module
public import QuartetBootstrap.Defs
import Mathlib.Tactic

@[expose] public noncomputable section

namespace QuartetBootstrap

namespace Moments

lemma centered {Ω : Type} (s : Finset Ω) (w f g : Ω → ℝ) (a b : ℝ) :
    (∑ x ∈ s, w x * ((f x - a) * (g x - b))) =
      (∑ x ∈ s, w x * (f x * g x)) - (∑ x ∈ s, w x * f x) * b -
      (∑ x ∈ s, w x * g x) * a + (∑ x ∈ s, w x) * (a * b) := by
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by ring)

lemma covariance {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω) (f g : Ω → ℝ) :
    mean law (fun x => (f x - mean law f) * (g x - mean law g)) =
      mean law (fun x => f x * g x) - mean law f * mean law g := by
  unfold mean
  rw [centered, law.normalized]
  ring

lemma first_moment {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (s : Finset Ω) (f : Ω → ℝ) :
    let p := ∑ x ∈ s, law.mass x
    let h := ∑ x ∈ s, law.mass x * f x
    h = p * (if 0 < p then h / p else 0) := by
  intro p h
  by_cases hp : 0 < p
  · rw [ite_eq_left hp, mul_div_cancel₀ _ hp.ne']
  rw [ite_eq_right hp, mul_zero]
  apply Finset.sum_eq_zero
  intro x hx
  have hxp : law.mass x ≤ p :=
    Finset.single_le_sum (fun y _ => law.nonnegative y) hx
  have hx0 := le_antisymm (hxp.trans (le_of_not_gt hp)) (law.nonnegative x)
  rw [hx0, zero_mul]

lemma partition {Ω T : Type} [Fintype Ω] [Fintype T] [DecidableEq T]
    (topology : Ω → T) (g : Ω → ℝ) :
    (∑ x, g x) = ∑ t : T, ∑ x ∈ Finset.univ.filter (fun x => topology x = t), g x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

end Moments

/-- Finite unconditional variance of the zero-extended coordinate. -/
theorem split_variance {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (select : Ω → Option Split) (lengths : Ω → ℝ) (s : Split)
    (hp : 0 < splitProbability law select s) :
    let p := splitProbability law select s
    let mu := mean law (extension select lengths s) / p
    let v := mean law (extension select (fun x => (lengths x - mu)^2) s) / p
    variance law (extension select lengths s) = p * v + p * (1 - p) * mu^2 := by
  intro p mu v
  let f := extension select lengths s
  have hmu : mean law f = p * mu := (mul_div_cancel₀ _ hp.ne').symm
  have hv : p * v = mean law (extension select (fun x => (lengths x - mu)^2) s) :=
    mul_div_cancel₀ _ hp.ne'
  have hs : mean law (extension select (fun x => (lengths x - mu)^2) s) =
      mean law (fun x => f x * f x) - 2 * mu * mean law f + mu^2 * p := by
    unfold p splitProbability mean
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases e : select x = some s <;> simp [f, extension, e]
    ring
  change variance law f = _
  rw [hv, hs, variance]
  simp only [pow_two]
  rw [Moments.covariance, hmu]
  ring

/-- Covariance for distinct mutually exclusive split coordinates. -/
theorem split_covariance {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (select : Ω → Option Split) (lengths : Ω → ℝ) (s t : Split) (hst : s ≠ t) :
    let a := extension select lengths s
    let b := extension select lengths t
    mean law (fun x => (a x - mean law a) * (b x - mean law b)) =
      -(mean law a * mean law b) := by
  intro a b
  have h : mean law (fun x => a x * b x) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases e : select x = some s <;> simp [a, b, extension, e, hst]
  rw [Moments.covariance, h, zero_sub]

/-- Covariance of arbitrary dimensions with absent values set to zero. Each topology
contributes its weighted within-group covariance and its between-group term. -/
theorem topology_covariance {Ω T I : Type} [Fintype Ω] [Fintype T] [DecidableEq T]
    (law : WeightedLaw Ω) (topology : Ω → T) (coordinates : Ω → I → Option ℝ) (i j : I) :
    let y := fun (k : I) (x : Ω) => (coordinates x k).getD 0
    let S := fun (t : T) => Finset.univ.filter (fun x => topology x = t)
    let p := fun (t : T) => ∑ x ∈ S t, law.mass x
    let mu := fun (t : T) (k : I) =>
      if 0 < p t then (∑ x ∈ S t, law.mass x * y k x) / p t else 0
    mean law (fun x => (y i x - mean law (y i)) * (y j x - mean law (y j))) =
      ∑ t : T, ((∑ x ∈ S t, law.mass x * ((y i x - mu t i) * (y j x - mu t j))) +
        p t * ((mu t i - mean law (y i)) * (mu t j - mean law (y j)))) := by
  intro y S p mu
  refine (Moments.partition topology (fun x =>
    law.mass x * ((y i x - mean law (y i)) * (y j x - mean law (y j))))).trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  have h (k : I) : (∑ x ∈ S t, law.mass x * y k x) = p t * mu t k :=
    Moments.first_moment law (S t) (y k)
  rw [Moments.centered, Moments.centered, h, h]
  unfold p S
  ring

end QuartetBootstrap
