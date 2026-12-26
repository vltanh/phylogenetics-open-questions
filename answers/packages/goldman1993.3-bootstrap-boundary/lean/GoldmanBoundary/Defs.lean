module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Filter MeasureTheory

namespace GoldmanBoundary

def Probability {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

noncomputable def probabilityOf {A : Type} [Fintype A] (p : A → ℝ)
    (event : A → Prop) : ℝ := by
  classical
  exact ∑ a, if event a then p a else 0

noncomputable def nucleotidePairLaw (p : ℝ) (code : Fin 16) : ℝ :=
  if code.val < 4 then (1 - p) / 4 else p / 12

def iidLaw {A : Type} {N : ℕ} (p : A → ℝ) (f : Fin N → A) : ℝ :=
  ∏ i, p (f i)

def multiplicity {A : Type} [DecidableEq A] {N : ℕ}
    (f : Fin N → A) (a : A) : ℕ := (Finset.univ.filter (fun i => f i = a)).card

def mismatches {N : ℕ} (f : Fin N → Fin 16) : ℕ :=
  (Finset.univ.filter (fun i => 4 ≤ (f i).val)).card

noncomputable def fittedP {N : ℕ} (f : Fin N → Fin 16) : ℝ :=
  min ((mismatches f : ℝ) / N) (3/4)

def matchesCount {N : ℕ} (f : Fin N → Fin 16) (i : Fin 4) : ℕ :=
  multiplicity f ⟨i.val, by have hi := i.isLt; omega⟩

def differencesCount {N : ℕ} (f : Fin N → Fin 16) (i : Fin 12) : ℕ :=
  multiplicity f ⟨i.val + 4, by have hi := i.isLt; omega⟩

noncomputable def saturatedLikelihood {A : Type} [Fintype A] [DecidableEq A]
    {N : ℕ} (f : Fin N → A) : ℝ :=
  ∏ a, ((multiplicity f a : ℝ) / N) ^ multiplicity f a

noncomputable def discrepancy {N : ℕ} (f : Fin N → Fin 16) : ℝ :=
  2 * Real.log (saturatedLikelihood f / iidLaw (nucleotidePairLaw (fittedP f)) f)

noncomputable def multGain {s : ℕ} (v : Fin s → ℕ) : ℝ :=
  2 * ∑ i, if v i = 0 then 0 else
    (v i : ℝ) * Real.log ((s : ℝ) * v i / (∑ j, (v j : ℝ)))

noncomputable def binGain (n k : ℕ) (p : ℝ) : ℝ :=
  2 * ((if k = 0 then 0 else (k : ℝ) * Real.log ((k : ℝ) / n / p)) +
    (if n ≤ k then 0 else
      ((n-k : ℕ) : ℝ) * Real.log (((n-k : ℕ) : ℝ) / n / (1-p))))

noncomputable def cdf (N : ℕ) (p x : ℝ) : ℝ :=
  probabilityOf (iidLaw (N := N) (nucleotidePairLaw p)) (fun f => discrepancy f ≤ x)

noncomputable def chiCDF (d : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else
    ((∫ t in (0:ℝ)..x, t ^ ((d : ℝ) / 2 - 1) * Real.exp (-t/2)) /
      ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)))

noncomputable def rareLimitCDF (intensity x : ℝ) : ℝ :=
  ∑' k : ℕ, (Real.exp (-intensity) * intensity ^ k / (k.factorial : ℝ)) *
    ∑ f : Fin k → Fin 12, ((1/12 : ℝ) ^ k) *
      chiCDF 3 (x - multGain (multiplicity f))

noncomputable def upperTail {N : ℕ} (p : ℝ) (x : ℝ) : ℝ :=
  probabilityOf (iidLaw (N := N) (nucleotidePairLaw p)) (fun f => x ≤ discrepancy f)

noncomputable def conditionalWeight (N : ℕ) (k : Fin (N+1)) (x : ℝ) : ℝ := by
  classical
  exact (∑ f : Fin N → Fin 16, if mismatches f = k.val ∧ x ≤ discrepancy f then 1 else 0) /
    ((N.choose k.val : ℝ) * (4 : ℝ) ^ (N-k.val) * (12 : ℝ) ^ k.val)

noncomputable def compositeTail {N : ℕ} (f : Fin N → Fin 16) : ℝ :=
  sSup {v : ℝ | ∃ p ∈ Set.Icc (0:ℝ) (3/4), v = upperTail (N := N) p (discrepancy f)}

def equalityClass {A : Type} {G : Type} [DecidableEq G] {N : ℕ}
    (classOf : A → G) (f : Fin N → A) (g : G) : ℕ := multiplicity (classOf ∘ f) g

noncomputable def conditionalTail {A G : Type} [Fintype A] [DecidableEq G] {N : ℕ}
    (classOf : A → G) (stat : (Fin N → A) → ℝ) (f : Fin N → A) : ℝ := by
  classical
  let sameCounts := fun other : Fin N → A => equalityClass classOf other = equalityClass classOf f
  exact (∑ other, if sameCounts other ∧ stat f ≤ stat other then 1 else 0) /
    (∑ other, if sameCounts other then 1 else 0)

noncomputable def oneSiteGain {A : Type} (laws : Set (A → ℝ)) (a : A) : ℝ :=
  -2 * Real.log (sSup ((fun p : A → ℝ => p a) '' laws))

end GoldmanBoundary
