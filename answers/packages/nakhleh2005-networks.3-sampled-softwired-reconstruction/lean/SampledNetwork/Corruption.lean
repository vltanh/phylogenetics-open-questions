module

public import SampledNetwork.Ambush
public import SampledNetwork.Experiment

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

namespace Proof

/-- Theorem `thm:adversary`. An attack changing only complete tree records. -/
theorem corrupted_networks (g : ℕ) (hg : 0 < g) :
    ∃ (family : (Fin g → Bool) → Network (Fin (g-1) ⊕ Fin g × Fin 7) (Fin g × Fin 3))
      (choose : (Fin g → Bool) → (Fin (g-1) ⊕ Fin g × Fin 7) → (Fin (g-1) ⊕ Fin g × Fin 7)),
      (∀ r, (family r).binaryTreeChild ∧ (family r).levelAtMost 1 ∧
        (∃ τ, (family r).temporal τ) ∧
        (∀ v, (family r).retic v ↔ ∃ i, v = .inr (i,3)) ∧
        (∀ a, (family r).legalSwitch (choose a))) ∧
      (∀ a i, choose a (.inr (i,3)) = .inr (i,if a i then 1 else 2)) ∧
      (∀ r z, (family r).isomorphic (family z) → r = z) ∧
      ∀ (m b : ℕ) (η : ℝ), 0 < η ∧ η ≤ 1/2 →
      ∀ (loss : (Fin g → Bool) → (Fin m → Finset (Finset (Fin g × Fin 3))) → ℝ),
      (∀ r y, 0 ≤ loss r y) → (∀ r s, r ≠ s → ∀ y, 1 ≤ loss r y + loss s y) →
      ∃ r, ∃ A : (Fin m → Finset (Finset (Fin g × Fin 3))) → Fin m → Finset (Finset (Fin g × Fin 3)),
        (∀ x, changeCount x (A x) ≤ b ∧ ∀ i, x i = A x i ∨
          ∃ s a, A x i = (family s).projectedClusters (choose a) univ) ∧
        (1 - (1-sparseTail m η b)^g)/2 ≤
          ∑ a : Flags m g, flagMass η a *
            loss r (A (fun i => (family r).projectedClusters (choose (a i)) univ)) := by
  refine ⟨Gall.net hg,Gall.sw,fun r => ⟨Gall.tree hg r,Gall.level hg r,
    ⟨_,Gall.temporal hg r⟩,Gall.hybrids hg r,Gall.legal hg r⟩,
    fun _ _ => rfl,Gall.distinct hg,?_⟩
  intro m b η hη loss nn err
  let valid := fun x => ∃ s a, x = Gall.observed hg s a
  have eq (r : Fin g → Bool) (a : Flags m g) :
      Damage.data (Gall.read hg) r a = fun i => Gall.observed hg r (a i) := by
    funext i
    exact Gall.encode hg r (a i)
  have good (r) (a : Flags m g) (i) :
      valid (Damage.data (Gall.read hg) r a i) := by
    rw [eq]
    exact ⟨r,a i,rfl⟩
  obtain ⟨r,A,c,h⟩ := Damage.worst_case b η hη (Gall.read hg) valid good loss nn err
  refine ⟨r,A,c,?_⟩
  simp_rw [eq] at h
  exact h

/-- Theorem `thm:scale`. The scale of the lower bound is the expected number of scarce columns, capped at one. -/
theorem tail_scale (m g b : ℕ) (η : ℝ) (hη : 0 < η ∧ η ≤ 1/2) :
    min 1 ((g:ℝ)*sparseTail m η b) / 4 ≤ (1 - (1-sparseTail m η b)^g)/2 := by
  let p := sparseTail m η b
  have nn (a : Bayes.Column m) : 0 ≤ Bayes.wt η a := by
    refine prod_nonneg fun i _ => ?_
    split <;> linarith [hη.1,hη.2]
  have hp : 0 ≤ p := sum_nonneg fun a _ => nn a
  have hp1 : p ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => nn a)).trans (Bayes.norm _ _).le
  let x := (g:ℝ)*p
  have h : (1-p)^g * (1+x) ≤ 1 := by
    have e : (1-p)^g ≤ Real.exp (-x) := by
      rw [show -x = (g:ℝ)*(-p) by unfold x; ring,Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) _
    have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hp
    calc
      _ ≤ Real.exp (-x) * Real.exp x := mul_le_mul e
        (by linarith [Real.add_one_le_exp x]) (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  change min 1 x / 4 ≤ (1 - (1-p)^g)/2
  rcases le_total 1 x with big|small
  · rw [min_eq_left big]
    nlinarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) g) (sub_nonneg.mpr big)]
  rw [min_eq_right small]
  have h1 : (1-p)^g ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr small)]

end Proof

end

end SampledNetwork
