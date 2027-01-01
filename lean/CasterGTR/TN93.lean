module

public import CasterGTR.RepeatedBasis
public import CasterGTR.RepeatedScore
import Mathlib.Tactic.LinearCombination

/-! # Equal decay rates in the Tamura–Nei model -/

@[expose] public noncomputable section

open Finset Phylogenetics Nucleotide CasterGTR.Repeated

namespace CasterGTR.TN93

/-- Besides the constant, the contrasts separate the classes,
the purines, and the pyrimidines, respectively. -/
inductive Index
  | unit | between | purine | pyrimidine
  deriving DecidableEq, Fintype

open Index

def contrast (π : Nucleotide → ℝ) : Index → Nucleotide → ℝ
  | .unit, _ => 1
  | .between, x => if x.IsPurine then piY π else -piR π
  | .purine, x => if x = A then π G else if x = G then -π A else 0
  | .pyrimidine, x => if x = C then π T else if x = T then -π C else 0

def rate (π : Nucleotide → ℝ) (a kR kY : ℝ) : Index → ℝ
  | .unit => 0
  | .between => a * (piR π + piY π)
  | .purine => kR * piR π + a * piY π
  | .pyrimidine => kY * piY π + a * piR π

private theorem sum_nucleotide (f : Nucleotide → ℝ) : ∑ x, f x = f A + f G + f C + f T := by
  rw [show (univ : Finset Nucleotide) = {A, G, C, T} by ext x; cases x <;> simp]
  simp [add_assoc]

theorem modes (π : Nucleotide → ℝ) (a kR kY : ℝ) (i : Index) :
    Mode (tn93Rate π a kR kY) (rate π a kR kY i) (contrast π i) := by
  intro x
  cases i <;> cases x <;>
    simp [sum_nucleotide, sum_erase_eq_sub, tn93Rate, withDiagonal, rate, contrast,
      Nucleotide.IsPurine, piR, piY] <;> ring

variable {π : Nucleotide → ℝ} {a kR kY : ℝ}

/-- Positive transversion rates connect every nucleotide to both members
of the other class. This also covers zero transition exchangeabilities. -/
theorem valid (hπ : ∀ x, 0 < π x) (ha : 0 < a) (hkR : 0 ≤ kR) (hkY : 0 ≤ kY) :
    IsRateMatrix (tn93Rate π a kR kY) ∧ IsReversible π (tn93Rate π a kR kY) ∧
      Connected (tn93Rate π a kR kY) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    simp only [tn93Rate, withDiagonal, ite_eq_right hij]
    split_ifs <;> exact mul_nonneg (hπ j).le (by first | assumption | exact ha.le)
  · intro i
    cases i <;>
      simp [tn93Rate, withDiagonal, sum_erase_eq_sub, sum_nucleotide, Nucleotide.IsPurine] <;> ring
  · intro i j
    by_cases h : i = j
    · rw [h]
    simp only [tn93Rate, withDiagonal, ite_eq_right h, ite_eq_right (Ne.symm h)]
    by_cases hp : i.IsPurine = j.IsPurine
    · simp only [hp, ↓reduceIte]; split <;> ring
    · simp [hp, Ne.symm hp]; ring
  · have step : ∀ i j : Nucleotide, i.IsPurine ≠ j.IsPurine →
        0 < tn93Rate π a kR kY i j := by
      intro i j h
      have hij : i ≠ j := fun he => h (congrArg _ he)
      simpa [tn93Rate, withDiagonal, hij, h] using mul_pos (hπ j) ha
    intro i j
    by_cases h : i.IsPurine = j.IsPurine
    · let x := if i.IsPurine then C else A
      have hx : i.IsPurine ≠ x.IsPurine := by cases i <;> simp [x, Nucleotide.IsPurine]
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (step i x hx))
        (step x j (by rw [← h]; exact hx.symm))
    · exact Relation.ReflTransGen.single (step i j h)

theorem independent (hπ : ∀ x, 0 < π x) : LinearIndependent ℝ (contrast π) := by
  have hR : 0 < piR π := add_pos (hπ A) (hπ G)
  have hY : 0 < piY π := add_pos (hπ C) (hπ T)
  have hU : (univ : Finset Index) = {unit, between, purine, pyrimidine} := by
    ext i; cases i <;> simp
  apply Fintype.linearIndependent_iff.mpr
  intro v hv
  have ha := congrFun hv A
  have hg := congrFun hv G
  have hc := congrFun hv C
  have ht := congrFun hv T
  simp [hU, contrast, Nucleotide.IsPurine] at ha hg hc ht
  have hvR : v purine = 0 := by
    apply (mul_eq_zero.mp (show v purine * piR π = 0 by
      unfold piR
      linear_combination ha - hg)).resolve_right hR.ne'
  have hvY : v pyrimidine = 0 := by
    apply (mul_eq_zero.mp (show v pyrimidine * piY π = 0 by
      unfold piY
      linear_combination hc - ht)).resolve_right hY.ne'
  simp [hvR, hvY] at ha hc
  have hvB : v between = 0 := by
    apply (mul_eq_zero.mp (show v between * (piR π + piY π) = 0 by
      linear_combination ha - hc)).resolve_right (add_pos hR hY).ne'
  simp [hvB] at ha
  intro i
  cases i <;> assumption

def basis (hπ : ∀ x, 0 < π x) : Module.Basis Index ℝ (Nucleotide → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (contrast π) (independent hπ)
    (by rw [Module.finrank_fintype_fun_eq_card]; decide)

theorem basis_modes (hπ : ∀ x, 0 < π x) (a kR kY : ℝ) (i : Index) :
    Mode (tn93Rate π a kR kY) (rate π a kR kY i) (basis hπ i) := by
  simpa [basis] using modes π a kR kY i

/-- Coincidence of the within-class rates, or equality of a transition
exchangeability and the transversion exchangeability, gives precisely
the Tamura–Nei generators with an independent equal-rate pair. Paper `ex:tn`. -/
theorem repeated_iff (hπ : ∀ x, 0 < π x) (ha : 0 < a) (hkR : 0 ≤ kR) (hkY : 0 ≤ kY) :
    (∃ (r : ℝ) (f g : Nucleotide → ℝ),
      Mode (tn93Rate π a kR kY) r f ∧ Mode (tn93Rate π a kR kY) r g ∧
        LinearIndependent ℝ ![f, g]) ↔
    kR * piR π + a * piY π = kY * piY π + a * piR π ∨ kR = a ∨ kY = a := by
  rw [repeated_iff_collision (basis_modes hπ a kR kY)]
  have hR : 0 < piR π := add_pos (hπ A) (hπ G)
  have hY : 0 < piY π := add_pos (hπ C) (hπ T)
  constructor
  · intro h
    by_contra! hn
    apply h
    have hb : 0 < a * (piR π + piY π) := by positivity
    have hr : 0 < kR * piR π + a * piY π := by positivity
    have hy : 0 < kY * piY π + a * piR π := by positivity
    have hbr : a * (piR π + piY π) ≠ kR * piR π + a * piY π := by
      intro he
      apply hn.2.1
      apply mul_right_cancel₀ hR.ne'
      linarith
    have hby : a * (piR π + piY π) ≠ kY * piY π + a * piR π := by
      intro he
      apply hn.2.2
      apply mul_right_cancel₀ hY.ne'
      linarith
    intro i j
    cases i <;> cases j <;>
      simp [rate, hb.ne, hb.ne', hr.ne, hr.ne', hy.ne, hy.ne', hbr, hbr.symm, hby, hby.symm,
        hn.1, hn.1.symm]
  · rintro (h | h | h) hinj
    · exact (show purine ≠ pyrimidine by decide) (hinj h)
    · exact (show between ≠ purine by decide) (hinj (by simp [rate, h, mul_add]))
    · exact (show between ≠ pyrimidine by decide)
        (hinj (by simp [rate, h, mul_add, add_comm]))

end CasterGTR.TN93
