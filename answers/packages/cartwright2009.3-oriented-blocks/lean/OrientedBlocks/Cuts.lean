module

public import OrientedBlocks.WordDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {f g : WordPair σ → ℝ} {z w a b : ℝ}

def cutEquiv (p : WordPair σ) :
    (Fin (p.1.length+1) × Fin (p.2.length+1)) ≃ Cuts p where
  toFun ij := ⟨((p.1.take ij.1,p.2.take ij.2), (p.1.drop ij.1,p.2.drop ij.2)),
    by simp [joinPair]⟩
  invFun q := (⟨q.1.1.1.length,by obtain ⟨q,h⟩ := q; subst p; simp [joinPair]⟩,
    ⟨q.1.1.2.length,by obtain ⟨q,h⟩ := q; subst p; simp [joinPair]⟩)
  left_inv ij := by
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ij
    simp [List.length_take_of_le (Nat.le_of_lt_succ hi),
      List.length_take_of_le (Nat.le_of_lt_succ hj)]
  right_inv q := by
    obtain ⟨⟨⟨x,y⟩,⟨u,v⟩⟩,h⟩ := q
    subst p
    apply Subtype.ext
    simp [joinPair]

local instance cutsFinite (p : WordPair σ) : Fintype (Cuts p) := Fintype.ofEquiv _ (cutEquiv p)

private theorem cut_sum (f g : WordPair σ → ℝ) (p : WordPair σ) :
    convolve f g p = ∑ q : Cuts p, f q.1.1 * g q.1.2 := by
  rw [←(cutEquiv p).sum_comp,Fintype.sum_prod_type,convolve]
  simp_rw [sum_range]
  rfl

theorem join_assoc (x y z : WordPair σ) :
    joinPair (joinPair (x,y),z) = joinPair (x,joinPair (y,z)) := by
  simp [joinPair]

private def tripleCuts (p : WordPair σ) :
    (Σ q : Cuts p, Cuts q.1.1) ≃ (Σ q : Cuts p, Cuts q.1.2) where
  toFun s :=
    ⟨⟨(s.2.1.1,joinPair (s.2.1.2,s.1.1.2)), by
        rw [←join_assoc,show joinPair (s.2.1.1,s.2.1.2) = s.1.1.1 from s.2.2]
        exact s.1.2⟩,
      ⟨(s.2.1.2,s.1.1.2),rfl⟩⟩
  invFun s :=
    ⟨⟨(joinPair (s.1.1.1,s.2.1.1),s.2.1.2), by
        rw [join_assoc,show joinPair (s.2.1.1,s.2.1.2) = s.1.1.2 from s.2.2]
        exact s.1.2⟩,
      ⟨(s.1.1.1,s.2.1.1),rfl⟩⟩
  left_inv s := by
    obtain ⟨⟨⟨xy,z⟩,h⟩,⟨⟨x,y⟩,h'⟩⟩ := s
    change joinPair (x,y) = xy at h'
    subst xy
    rfl
  right_inv s := by
    obtain ⟨⟨⟨x,yz⟩,h⟩,⟨⟨y,z⟩,h'⟩⟩ := s
    change joinPair (y,z) = yz at h'
    subst yz
    rfl

theorem convolve_assoc (f g h : WordPair σ → ℝ) :
    convolve (convolve f g) h = convolve f (convolve g h) := by
  funext p
  simp_rw [cut_sum,sum_mul,mul_sum]
  rw [←Fintype.sum_sigma',←Fintype.sum_sigma']
  refine Fintype.sum_equiv (tripleCuts p) _ _ (fun t => mul_assoc _ _ _)

theorem convolve_nonneg (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    ∀ p, 0 ≤ convolve f g p := fun p => by
  rw [cut_sum]
  exact sum_nonneg fun i _ => mul_nonneg (hf _) (hg _)

theorem product_sum {ι κ : Type} {F : ι → ℝ} {G : κ → ℝ}
    (hf : ∀ i, 0 ≤ F i) (hg : ∀ j, 0 ≤ G j) (h₁ : HasSum F a) (h₂ : HasSum G b) :
    HasSum (fun t : ι × κ => F t.1 * G t.2) (a*b) := by
  apply h₁.mul h₂
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hf _) (hg _))]
  simp_rw [tsum_mul_left,h₂.tsum_eq]
  exact ⟨fun i => h₂.summable.mul_left _,h₁.summable.mul_right _⟩

theorem weighted_nonneg (hf : ∀ p, 0 ≤ f p) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ∀ p, 0 ≤ weighted f z w p := fun p =>
  mul_nonneg (mul_nonneg (hf p) (pow_nonneg hz _)) (pow_nonneg hw _)

theorem convolve_weight (hz : 0 ≤ z) (hw : 0 ≤ w) (hf : HasWeight f z w a)
    (hg : HasWeight g z w b) : HasWeight (convolve f g) z w (a*b) := by
  refine ⟨convolve_nonneg hf.1 hg.1,?_⟩
  have H := product_sum (weighted_nonneg hf.1 hz hw) (weighted_nonneg hg.1 hz hw) hf.2 hg.2
  refine (H.tsum_fiberwise joinPair).congr_fun (fun p => ?_)
  change weighted (convolve f g) z w p =
    ∑' t : Cuts p, weighted f z w t.1.1 * weighted g z w t.1.2
  rw [tsum_fintype,weighted,cut_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro t _
  obtain ⟨⟨x,y⟩,h⟩ := t
  subst p
  simp only [joinPair,weighted,List.length_append,pow_add]
  ring
end OrientedBlocks
