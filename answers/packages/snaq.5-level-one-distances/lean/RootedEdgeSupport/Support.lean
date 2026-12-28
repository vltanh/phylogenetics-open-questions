module

public import RootedEdgeSupport.Matching
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


open Finset
universe z

variable {E : Type u} {F : Type v} {K : Type w} [DecidableEq K]
    {R : Finset E} {S : Finset F} {a : E → K} {b : F → K}

theorem share_characterization {E : Type u} {F : Type v} {K : Type w} [DecidableEq K]
    (R : Finset E) (S : Finset F) (a : E → K) (b : F → K)
    (f : E → ℚ) (k : K) (hk : k ∈ keys R a)
    (same : ∀ e ∈ copies R a k, ∀ e' ∈ copies R a k, f e = f e') :
    (∑ e ∈ copies R a k, f e) = (min (copies R a k).card (copies S b k).card : ℕ) ↔
      ∀ e ∈ copies R a k, f e = share R S a b e := by
  have pos : (0:ℚ) < (copies R a k).card := Nat.cast_pos.mpr (copies_pos.mpr hk)
  constructor
  · intro h e he
    have eq := sum_congr (s₁ := copies R a k) (s₂ := copies R a k) rfl
      (fun x hx => same x hx e he)
    rw [eq,sum_const,nsmul_eq_mul] at h
    rw [share, (mem_copies.mp he).2, fraction, ← h]
    exact (mul_div_cancel_left₀ _ pos.ne').symm
  · intro h
    have eq : ∀ e ∈ copies R a k,
        f e = fraction (copies R a k).card (copies S b k).card :=
      fun e he => by rw [h e he,share,(mem_copies.mp he).2]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,fraction,mul_div_cancel₀ _ pos.ne']

lemma share_sum (R : Finset E) (S : Finset F) (a : E → K) (b : F → K) :
    ∑ e ∈ R, share R S a b e = (overlap R S a b : ℚ) := by
  have subset : ∀ e ∈ R, a e ∈ keys R a := fun e h => mem_image_of_mem a h
  rw [← sum_fiberwise_of_maps_to subset,overlap,Nat.cast_sum]
  refine sum_congr rfl ?_
  intro k hk
  exact (share_characterization R S a b _ k hk
    (fun e he f hf => by unfold share; rw [(mem_copies.mp he).2,(mem_copies.mp hf).2])).mpr
      (fun _ _ => rfl)

lemma share_range (R : Finset E) (S : Finset F) (a : E → K) (b : F → K) (e : E) :
    0 ≤ share R S a b e ∧ share R S a b e ≤ 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
   div_le_one_of_le₀ (Nat.cast_le.mpr (min_le_left _ _)) (Nat.cast_nonneg _)⟩

theorem support_multiplicities {E : Type u} {F : Type v} {K : Type w} {B : Type z}
    [DecidableEq K] (R : Finset E) (a : E → K) (I : Finset B) (w : B → ℚ)
    (S : B → Finset F) (b : B → F → K)
    (nonneg : ∀ i ∈ I, 0 ≤ w i) (positive : 0 < ∑ i ∈ I, w i) :
    (∀ e, 0 ≤ support R a I w S b e ∧ support R a I w S b e ≤ 1) ∧
      (∑ e ∈ R, support R a I w S b e) =
      (∑ i ∈ I, w i * (overlap R (S i) a (b i) : ℚ)) / (∑ i ∈ I, w i) := by
  constructor
  · intro e
    refine ⟨div_nonneg ?_ positive.le,div_le_one_of_le₀ ?_ positive.le⟩
    · exact sum_nonneg (fun i hi => mul_nonneg (nonneg i hi) (share_range _ _ _ _ _).1)
    · exact sum_le_sum (fun i hi => mul_le_of_le_one_right (nonneg i hi) (share_range _ _ _ _ _).2)
  · unfold support
    rw [← sum_div,sum_comm]
    simp_rw [← mul_sum,share_sum]

lemma indicator (hr : Set.InjOn a R) (hs : Set.InjOn b S) (e : E) (he : e ∈ R) :
    share R S a b e = if a e ∈ keys S b then 1 else 0 := by
  have h : a e ∈ keys R a := mem_image_of_mem a he
  rw [share,unit_copies hr,unit_copies hs,ite_eq_left h]
  split <;> simp [fraction]

theorem edge_support_sum {E : Type u} {B : Type v} {K : Type w}
    [DecidableEq K] (reference : Finset E) (refKey : E → K)
    (injectiveRef : Set.InjOn refKey (↑reference : Set E))
    (indices : Finset B) (weights : B → ℚ) (samples : B → Finset K)
    (nonneg : ∀ b ∈ indices, 0 ≤ weights b) (positive : 0 < ∑ b ∈ indices, weights b) :
    (∑ e ∈ reference, edgeSupport indices weights samples (refKey e)) =
      (∑ b ∈ indices, weights b * ((keys reference refKey ∩ samples b).card : ℚ)) /
        (∑ b ∈ indices, weights b) := by
  have inj (i : B) : Set.InjOn (id : K → K) (samples i) := fun _ _ _ _ e => e
  have eq (i : B) : keys (samples i) id = samples i := by simp [keys]
  have total := (support_multiplicities reference refKey indices weights samples
    (fun _ => id) nonneg positive).2
  simp_rw [strict_overlap injectiveRef (inj _),eq] at total
  rw [← total]
  refine sum_congr rfl ?_
  intro e he
  unfold support edgeSupport
  refine congrArg (fun q : ℚ => q / (∑ i ∈ indices, weights i)) (sum_congr rfl ?_)
  intro i _
  rw [indicator injectiveRef (inj i) _ he,eq]
  split <;> simp

end RootedEdgeSupport
