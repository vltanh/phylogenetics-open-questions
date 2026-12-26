import Mathlib

/-!
Finite stochastic operations. These definitions are literal probability tables,
not an assumed deterministic or spectral representation.
-/
namespace StochasticConsensus

open scoped BigOperators

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

def point (x : S) : S → ℝ := fun z => if z = x then 1 else 0

structure Kernel (S : Type*) [Fintype S] [DecidableEq S] where
  prob : S → S → S → ℝ
  nonneg : ∀ x y z, 0 ≤ prob x y z
  total : ∀ x y, ∑ z, prob x y z = 1
  comm : ∀ x y z, prob x y z = prob y x z
  diag : ∀ x z, prob x x z = point x z
  assoc : ∀ x y z w,
    (∑ u, prob x y u * prob u z w) =
      ∑ u, prob y z u * prob x u w

def left (K : Kernel S) (x : S) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun v w := ∑ y, K.prob x y w * v y
  map_add' u v := by
    ext w
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext w
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro y hy
    ring

def empirical {I : Type*} [Fintype I] (weight : I → ℝ) (profile : I → S) : S → ℝ :=
  fun x => ∑ i, if profile i = x then weight i else 0

def push {T : Type*} [Fintype T] [DecidableEq T]
    (f : S → T) (p : S → ℝ) : T → ℝ :=
  fun t => ∑ s, if f s = t then p s else 0

def mix (a : ℝ) (p : S → ℝ) (b : ℝ) (q : S → ℝ) : S → ℝ :=
  fun x => (a * p x + b * q x) / (a + b)

def KernelNeutral {G : Type*} (K : Kernel S) (act : G → Equiv S S) : Prop :=
  ∀ g x y z, K.prob (act g x) (act g y) (act g z) = K.prob x y z

def KernelPareto {F : Type*} (K : Kernel S) (feature : S → Set F) : Prop :=
  ∀ x y z, 0 < K.prob x y z → feature x ∩ feature y ⊆ feature z

end
end StochasticConsensus
