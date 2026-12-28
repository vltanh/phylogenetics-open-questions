module

public import OrderedDisplays.Observation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X V W : Type} {N : Net X V} {M : Net X W}
  {u w : Node X} {a b : Arc X} {p q r : Route X} {i j : Key X} {x : X} {d : ℝ}

namespace Net

variable [Fintype V] [DecidableEq V]

abbrev Factor (N : Net X V) := (v : V) → (experiment (N.tree v)).State → ℝ

def tensor (f : N.Factor) (s : N.Space) : ℝ := ∏ v, f v (s v)

lemma tensor_advance (N : Net X V) (k : ℕ) (f : N.Factor) :
    N.chain.advance k (tensor f) =
      tensor (N := N) (fun v => (experiment (N.tree v)).chain.advance k (f v)) := by
  funext s
  simp only [tensor,Chain.advance,chain,Fintype.prod_sum,Finset.prod_mul_distrib]

lemma tensor_mean (N : Net X V) (f : N.Factor) :
    N.chain.mean (tensor f) =
      ∏ v, (experiment (N.tree v)).chain.mean (f v) := by
  simp only [tensor,Chain.mean,chain,Fintype.prod_sum,Finset.prod_mul_distrib]

lemma tensor_pair (N : Net X V) (k : ℕ) (f g : N.Factor) :
    N.chain.pair k (tensor f) (tensor g) =
      ∏ v, (experiment (N.tree v)).chain.pair k (f v) (g v) := by
  unfold Chain.pair
  rw [tensor_advance,← tensor_mean]
  congr 1
  funext i
  simp only [tensor,Finset.prod_mul_distrib]

theorem stationary (h : N.Sound) : N.chain.Stationary := by
  classical
  have hs (v : V) := (experiment_properties (h.2.1 v)).1
  constructor
  · intro s
    exact Finset.prod_pos fun v _ => (hs v).prior_pos _
  · have ht := Fintype.prod_sum (fun v => (experiment (N.tree v)).chain.prior)
    simp only [chain,← ht]
    simp only [fun v => (hs v).total,Finset.prod_const_one]
  · intro s t
    simp only [chain,fun v => (hs v).init, Fintype.prod_boole,← funext_iff]
    by_cases he : s = t <;> simp [he]
  · intro k s t
    simp only [chain,fun v => (hs v).next k,Fintype.prod_sum,Finset.prod_mul_distrib]
  · intro s t
    exact Finset.prod_nonneg fun v _ => (hs v).nonneg _ _
  · intro k s
    have ht := Fintype.prod_sum (fun v => (experiment (N.tree v)).chain.jump k (s v))
    simp only [chain,← ht]
    simp only [fun v => (hs v).row,Finset.prod_const_one]
  · intro k s
    have ht := Fintype.prod_sum (fun v u => (experiment (N.tree v)).chain.prior u *
      (experiment (N.tree v)).chain.jump k u (s v))
    simp only [Finset.prod_mul_distrib,fun v => (hs v).invariant] at ht
    exact ht.symm

theorem invertible (h : N.Sound) : N.chain.invertible := by
  classical
  apply (LinearMap.injective_iff_surjective (f := N.chain.transport 1)).mpr
  have hit (s : N.Space) : ∃ f, N.chain.transport 1 f = atom s := by
    have pre (v : V) :
        ∃ f, (experiment (N.tree v)).chain.advance 1 f = atom (s v) :=
      LinearMap.surjective_of_injective (f := (experiment (N.tree v)).chain.transport 1)
        (experiment_properties (h.2.1 v)).2 _
    choose f hf using pre
    refine ⟨tensor f,?_⟩
    change N.chain.advance 1 (tensor f) = _
    rw [tensor_advance]
    funext t
    simp only [tensor,hf,atom,Fintype.prod_boole,← funext_iff]
  choose f hf using hit
  intro g
  refine ⟨∑ s, g s • f s,?_⟩
  rw [map_sum]
  funext t
  simp [map_smul,hf,Finset.sum_apply,atom,mul_ite]

theorem size (N : Net X V) :
    Fintype.card N.Space = 2^∑ v, ((labels (N.tree v)).length - 1) := by
  rw [Fintype.card_pi]
  simp only [experiment_size,Finset.prod_pow_eq_pow_sum]

end Net

end Network

end OrderedDisplays
