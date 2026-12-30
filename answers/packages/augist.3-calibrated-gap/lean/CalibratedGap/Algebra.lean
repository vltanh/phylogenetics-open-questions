module

public import CalibratedGap.PolyDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {d : ℕ} {A D : Fin d → ℕ} {F H : (Fin d → ℝ) → ℝ}

lemma monomialBound (c : ℚ) (e : Fin d → ℕ) (he : ∀ j, e j ≤ D j) :
    DegreeBound D (fun x => (c : ℝ) * ∏ j, x j ^ e j) := by
  refine ⟨Finsupp.single e c, fun x => ?_, ?_⟩
  · unfold eval
    exact Finsupp.sum_single_index (by simp)
  · intro i hi
    rw [mem_singleton.mp (Finsupp.support_single_subset hi)]
    exact he

lemma constantBound (c : ℚ) : DegreeBound D (fun _ => (c : ℝ)) := by
  simpa using monomialBound (D := D) c 0 (fun j => Nat.zero_le _)

lemma DegreeBound.add (hf : DegreeBound D F) (hg : DegreeBound D H) :
    DegreeBound D (fun x => F x + H x) := by
  obtain ⟨P,hp,hP⟩ := hf
  obtain ⟨Q,hq,hQ⟩ := hg
  refine ⟨P+Q,fun x => ?_,?_⟩
  · dsimp only
    rw [← hp, ← hq]
    unfold eval
    exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])
  · intro i hi
    exact (mem_union.mp (Finsupp.support_add hi)).elim (hP i) (hQ i)

lemma sumBound {ι : Type} (s : Finset ι) {f : ι → (Fin d → ℝ) → ℝ}
    (h : ∀ i ∈ s, DegreeBound D (f i)) :
    DegreeBound D (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constantBound (D := D) 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma DegreeBound.mul (hf : DegreeBound D F) (hg : DegreeBound A H) :
    DegreeBound (D+A) (fun x => F x * H x) := by
  obtain ⟨P,hp,hP⟩ := hf
  obtain ⟨Q,hq,hQ⟩ := hg
  simp_rw [← hp, ← hq, eval, Finsupp.sum, sum_mul, mul_sum]
  apply sumBound
  intro i hi
  apply sumBound
  intro j hj
  convert monomialBound (D := D+A) (P i * Q j) (i+j)
    (fun k => Nat.add_le_add (hP i hi k) (hQ j hj k)) using 1
  funext x
  simp only [Pi.add_apply, pow_add,prod_mul_distrib, Rat.cast_mul]
  ring

lemma DegreeBound.scale (hf : DegreeBound D F) (c : ℚ) :
    DegreeBound D (fun x => (c : ℝ) * F x) := by
  simpa only [zero_add] using (constantBound (D := 0) c).mul hf

lemma prodBound {ι : Type} (s : Finset ι) {f : ι → (Fin d → ℝ) → ℝ}
    {b : ι → Fin d → ℕ} (h : ∀ i ∈ s, DegreeBound (b i) (f i)) :
    DegreeBound (∑ i ∈ s, b i) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constantBound (D := (0 : Fin d → ℕ)) 1
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end CalibratedGap
