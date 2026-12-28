module

public import CircularValidation.Local
public import CircularValidation.Mixture

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


lemma coef_mix {I : Type} [Fintype I] (w : I → ℝ) (D : I → Distance n) (σ : Order n) (p : Chord n) :
    coefficient (inOrder σ (blend w D)) p = ∑ r, w r * coefficient (inOrder σ (D r)) p := by
  simp only [coefficient,inOrder,blend,← sum_add_distrib,← sum_sub_distrib,sum_div]
  exact sum_congr rfl (fun _ _ => by ring)

lemma dis_mix {I : Type} [Fintype I] (w : I → ℝ) (D : I → Distance n)
    (σ : Order n) (b : ∀ i, circular (inOrder σ (D i))) :
    isDissimilarity (inOrder σ (blend w D)) := by
  constructor
  · exact fun i j => sum_congr rfl (fun r _ => congrArg (w r * ·) ((b r).dis.1 i j))
  · intro i
    exact sum_eq_zero fun r _ => by
      change w r * inOrder σ (D r) i i = _
      rw [(b r).dis.2 i,mul_zero]

/-- `thm:mix` A common circular order makes isolation linear in nonnegative mixtures of distances. -/
theorem Proof.mixture {n : ℕ} {I : Type} [Fintype I] (w : I → ℝ) (h : ∀ i, 0 ≤ w i)
    (D : I → Distance n) (σ : Order n) (b : ∀ i, circular (inOrder σ (D i))) :
    circular (inOrder σ (blend w D)) ∧
    ∀ B, properSide B → isolation (blend w D) B = ∑ i, w i * isolation (D i) B := by
  have t : circular (inOrder σ (blend w D)) := by
    apply (Proof.circular_coordinates _ (dis_mix w D σ b)).2.2.mpr
    intro p g
    rw [coef_mix]
    exact sum_nonneg fun i _ => mul_nonneg (h i)
      ((Proof.circular_coordinates _ (b i).dis).2.2.mp (b i) p g)
  refine ⟨t,fun B j => ?_⟩
  have a := Proof.canonical_split _ B j σ t
  have c := fun i => Proof.canonical_split _ B j σ (b i)
  by_cases l : ∃ p ∈ chords n, aligned (B ∘ σ) p
  · obtain ⟨p,m,z⟩ := l
    rw [a.1 _ m z,coef_mix]
    exact sum_congr rfl fun i _ => by rw [(c i).1 _ m z]
  push Not at l
  rw [a.2 l]
  exact (sum_eq_zero fun i _ => by rw [(c i).2 l,mul_zero]).symm

lemma cut_tree (A : Fin n → Bool) : treeCondition (simpleCut A) := by
  constructor
  · intro t _
    simp only [gap,simpleCut]
    cases A t.a <;> cases A t.b <;> cases A t.c <;> cases A t.e <;> norm_num
  · intro i j k
    simp only [simpleCut]
    cases A i <;> cases A j <;> cases A k <;> norm_num

def block : Fin 4 → Prop := fun i => i.val < 2

lemma block_witness : paired block ⟨0,1,2,3⟩ := by
  unfold paired side block
  decide

lemma constituent : isolation (simpleCut (patterns 0)) block = 1 := by
  have w (i) : block i ↔ patterns 0 i = true := by fin_cases i <;> simp [block,patterns]
  apply isolation_min _ _ block_witness
  · norm_num [contrast,diagonal,thirdSum,firstSum,simpleCut,patterns]
  intro t e
  simp only [paired,side,w,Bool.not_eq_true] at e
  rcases e with ⟨x,y,z,u⟩|⟨x,y,z,u⟩ <;>
    norm_num [contrast,diagonal,thirdSum,firstSum,simpleCut,x,y,z,u]

/-- `ex:mixture` A uniform mixture of incompatible quartet cuts has exactly the distances of a star. -/
theorem Proof.star_alias :
    (∀ i, treeCondition (simpleCut (patterns i))) ∧
    blend (fun _ : Fin 3 => 1/3) (fun i => simpleCut (patterns i)) = star ∧
    isolation (simpleCut (patterns 0)) (fun i => i.val < 2) = 1 ∧
    isolation star (fun i => i.val < 2) = 0 := by
  refine ⟨fun _ => cut_tree _,?_,constituent,?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [blend,Fin.sum_univ_succ,simpleCut,patterns,star]
  · apply isolation_min _ _ block_witness _ (fun _ _ => contrast_nn _ _)
    norm_num [contrast,diagonal,thirdSum,firstSum,star]

end
end CircularValidation
