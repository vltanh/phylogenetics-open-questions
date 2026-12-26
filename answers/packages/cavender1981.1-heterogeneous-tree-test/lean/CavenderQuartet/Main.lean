module
public import CavenderQuartet.Stationary
public import CavenderQuartet.Laws
public import CavenderQuartet.Overlap
public import CavenderQuartet.Test
public import CavenderQuartet.Saturation
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical


lemma redraw_nonneg {m f : ℝ} (hm : m ∈ Set.Icc (-1:ℝ) 1)
    (hf : f ∈ Set.Icc (0:ℝ) 1) (x y : Bool) : 0 ≤ redraw m f x y := by
  have h := sub_nonneg.mpr hf.2
  have a := mul_le_mul_of_nonneg_left hm.1 h
  have b := mul_le_mul_of_nonneg_left hm.2 h
  cases x <;> cases y <;> norm_num [redraw,sign] <;> linarith [hf.1]

theorem stationary_law (s : Split) (p : Fin 4 → ℝ) (m t : ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hm : m ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    isLaw (stationary s m p t) := by
  constructor
  · intro x
    apply sum_nonneg
    intro u _
    apply mul_nonneg _ (prod_nonneg (fun i _ => redraw_nonneg hm (hp i) _ _))
    apply mul_nonneg _ (redraw_nonneg hm ht _ _)
    cases u.1 <;> norm_num [sign] <;> linarith [hm.1,hm.2]
  · unfold stationary redraw
    rw [total (b := fun (u : Bool × Bool) i =>
      p i * sign (if side s i then u.1 else u.2) + (1-p i)*m)]
    norm_num [Fintype.sum_prod_type,sign]
    ring

lemma fixed_parity (x : Pattern) (hx : ∀ i, x i = x 0) (k : Fin 7) :
    signProducts x k = 1 := by
  have he : x = fun _ => x 0 := funext hx
  rw [he]
  cases x 0 <;> fin_cases k <;> norm_num [signProducts,sign,Fin.prod_univ_four]

theorem variable_null (s : Split) (L : Law) (h : respectsSplit s (moments L))
    (hv : 0 < variableMass L) :
    isLaw L → isLaw (variableOnly L) ∧ respectsSplit s (moments (variableOnly L)) := by
  intro valid
  have scale (i : Fin 7) :
      moments (variableOnly L) 6 - moments (variableOnly L) i =
        (moments L 6 - moments L i) / variableMass L := by
    simp only [moments, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply sum_congr rfl
    intro x _
    by_cases hx : ∀ i, x i = x 0
    · simp [variableOnly,hx,fixed_parity x hx]
    · simp only [variableOnly,ite_eq_right hx]
      ring
  have ih (i : Fin 7) (hi : moments L 6 ≤ moments L i) :
      moments (variableOnly L) 6 ≤ moments (variableOnly L) i := by
    apply sub_nonpos.mp
    rw [scale]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) hv.le
  refine ⟨⟨?_,?_⟩,ih _ h.1,ih _ h.2⟩
  · intro x
    apply div_nonneg _ hv.le
    split
    · exact le_rfl
    · exact valid.1 _
  · unfold variableOnly
    simp only [← Finset.sum_div]
    exact div_self hv.ne'

theorem power_bound (rootOnly : Bool) {n : ℕ} (test : (Fin n → Pattern) → ℝ) (a : ℝ)
    (level : ∀ (z : Fin n → Pattern) (d : ℝ), d ∈ Set.Ioo (0:ℝ) 1 →
      randomizedRisk (fun i => family rootOnly (z i) d) test ≤ a)
    (alternative : (Fin n → Pattern) → ℝ) (ha : ∀ z, 0 ≤ alternative z)
    (ht : ∑ z, alternative z = 1) :
    ∑ z, alternative z * test z ≤ a := by
  calc
    _ ≤ ∑ z, alternative z * a :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (pointwise_limit rootOnly test a level z) (ha z)
    _ = a := by rw [← Finset.sum_mul,ht,one_mul]

end CavenderQuartet
