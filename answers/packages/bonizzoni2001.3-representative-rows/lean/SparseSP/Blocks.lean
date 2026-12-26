module
public import SparseSP.Targets
@[expose] public noncomputable section
namespace SparseSP
open Finset

theorem shared {A : Type} (d : A → A → ℝ) (m : ℝ) (metric : Matrix d m)
    (x y z a : A) :
    d y z ≤ d x z + d a x + d a y := by
  linarith [metric.2.2.1 y a z,metric.2.2.1 a x z,metric.2.1 a y]

theorem copies {I : Type} [Fintype I] [Nonempty I] (price : I → ℝ) (inner : ℝ)
    (non : 0 ≤ inner) :
    ∃ i, Fintype.card I * price i ≤ (∑ j, price j) + inner := by
  obtain ⟨i,_,best⟩ := exists_min_image univ price univ_nonempty
  have le := sum_le_sum (s := univ) (f := fun _ => price i) (g := price) best
  simp only [sum_const,card_univ,nsmul_eq_mul] at le
  exact ⟨i,le.trans (le_add_of_nonneg_right non)⟩

theorem block (old new a b good next before after z h : ℝ)
    (star : 0 ≤ a) (few : z ≤ 2*h)
    (choice : next + (z+h)*b ≤ good + (z+h)*a)
    (cross : after ≤ before + z*(a+b))
    (score : new-old = (next-good)+(after-before)) :
    new + h*b ≤ old + h*a + 4*h*a := by
  linarith [mul_le_mul_of_nonneg_right few star]

theorem reassemble {I : Type} [Fintype I] (a b old new : I → ℝ)
    (h s t opt val : ℝ)
    (each : ∀ i, new i + h*b i ≤ old i + h*a i + 4*h*a i)
    (rad : ∑ i, a i = s) (out : ∑ i, b i = t)
    (first : ∑ i, old i = opt) (last : ∑ i, new i = val) :
    val + h*t ≤ opt + 5*h*s := by
  have le := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    rad,out,first,last] at le
  linarith

theorem normalize (k opt s t val h : ℝ) (pos : 0 < h) (least : opt ≤ val)
    (center : k*s ≤ 2*opt)
    (join : val + (h*k)*t ≤ opt + 5*(h*k)*s) :
    val + h*(k*t) ≤ opt + 10*h*opt ∧ k*t ≤ 10*opt := by
  have le : val + h*(k*t) ≤ opt + 10*h*opt := by
    linarith [mul_le_mul_of_nonneg_left center pos.le]
  exact ⟨le,le_of_mul_le_mul_left (by linarith : h*(k*t) ≤ h*(10*opt)) pos⟩

theorem markers {I J : Type} [DecidableEq J] [Nonempty J] (m : Finset I)
    (tiles : I → Finset J) (dirty : Finset J) (s : ℕ)
    (apart : ∀ i ∈ m, ∀ j ∈ m, ∀ a, a ∈ tiles i → a ∈ tiles j → i = j)
    (budget : dirty.card ≤ s) (many : s < m.card) :
    ∃ i ∈ m, ∀ a ∈ tiles i, a ∉ dirty := by
  classical
  by_contra! bad
  choose! f hf live using bad
  have small : m.card ≤ dirty.card := by
    apply card_le_card_of_injOn f (fun i hi => live i hi)
    intro i hi j hj eq
    exact apart i hi j hj (f j) (eq ▸ hf i hi) (hf j hj)
  omega

theorem locations {I : Type} [Fintype I] (rare : I → Finset ℕ) (s : ℕ)
    (bound : ∀ i, (rare i).card ≤ s) :
    ∃ slots, Sparse rare slots ∧ slots.card ≤ Fintype.card I * s := by
  refine ⟨univ.biUnion rare,fun i z h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩,?_⟩
  simpa using card_biUnion_le_card_mul univ rare s (fun i _ => bound i)

end SparseSP
