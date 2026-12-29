module

public import FixedTierMixing.Green

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V T : Type*} [Fintype V] {P : Kernel V} {μ : V → ℝ} {B : ℝ}

noncomputable def bvp (P : Kernel V) (S : Set V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := if x ∈ S then f x else f x - act P f x
  map_add' f g := by
    ext x
    by_cases h : x ∈ S <;> simp [h,act,mul_add,sum_add_distrib]
    ring
  map_smul' c f := by
    ext x
    by_cases h : x ∈ S <;> simp [h,act,mul_left_comm _ c,← mul_sum,mul_sub]

lemma bvp_injective (p : Reversible P μ) (comp : Comparison P μ B)
    (S : Set V) (s : S.Nonempty) : Function.Injective (bvp P S) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f h
  have z (x) : (if x ∈ S then f x else f x - act P f x) = 0 := congrFun h x
  have no : green P μ f f = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ S
    · simp [show f x = 0 from by simpa [hx] using z x]
    · rw [show f x - act P f x = 0 from by simpa [hx] using z x,mul_zero]
  obtain ⟨a,ha⟩ := s
  ext x
  rw [constant_of_no_energy p comp f (by rw [← green_energy p,no,mul_zero]) x a]
  simpa [ha] using z a

/-- `lem:hitting` -/
theorem hitting_exists {V T : Type*} [Fintype V] [Nonempty T]
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (B : ℝ) (comp : Comparison P μ B)
    (J : T → V) (j : Function.Injective J) : ∃! A, Hitting P J A := by
  have inj := bvp_injective p comp (Set.range J) (Set.range_nonempty _)
  have solve := LinearMap.surjective_of_injective inj
  choose a eq using fun t : T => solve (fun x => if x = J t then (1 : ℝ) else 0)
  have eq' (t : T) (x : V) :
      (if x ∈ Set.range J then a t x else a t x - act P (a t) x) =
        if x = J t then 1 else 0 := congrFun (eq t) x
  have hit : Hitting P J (fun x t => a t x) := by
    constructor
    · exact fun s t => by simpa [Set.mem_range_self,j.eq_iff] using eq' t (J s)
    · intro x hx t
      have ne : x ≠ J t := fun e => hx ⟨_,e.symm⟩
      exact (sub_eq_zero.mp (by simpa [hx,ne] using eq' t x)).symm
  refine ⟨_,hit,?_⟩
  intro A ha
  funext x t
  suffices (fun z => A z t) = a t from congrFun this x
  apply inj
  ext z
  change (if z ∈ Set.range J then A z t else A z t - act P (fun y => A y t) z) =
    if z ∈ Set.range J then a t z else a t z - act P (a t) z
  by_cases hz : z ∈ Set.range J
  · rw [ite_eq_left hz,ite_eq_left hz]
    obtain ⟨s,rfl⟩ := hz
    exact (ha.boundary s t).trans (hit.boundary s t).symm
  rw [ite_eq_right hz,ite_eq_right hz,ha.outside z hz t,show act P (a t) z = a t z from hit.outside z hz t,
    sub_self,sub_self]

end FixedTierMixing.Proof
