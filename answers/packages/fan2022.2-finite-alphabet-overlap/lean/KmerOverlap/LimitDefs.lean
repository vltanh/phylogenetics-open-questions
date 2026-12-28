module

public import KmerOverlap.Core

@[expose] public section

open scoped BigOperators Topology

namespace KmerOverlap

variable {A I : Type} {h : ℕ}

abbrev Context (A I : Type) (h : ℕ) := I → (Fin h → A)
abbrev Imbalance (A I : Type) (h : ℕ) := I → (Fin h → A) → ℤ
abbrev FreeCoordinate (A I : Type) (a : A) (h : ℕ) := I × FreeWord A a h

noncomputable def contextDelta [DecidableEq A] (s t : Context A I h) : Imbalance A I h :=
  fun i w => (if s i = w then 1 else 0) - (if t i = w then 1 else 0)

def countDelta [Fintype A] (c : Counts A I (h + 1)) : Imbalance A I h :=
  fun i w => (∑ b : A, (c i (Fin.snoc w b) : ℤ)) -
             (∑ b : A, (c i (Fin.cons b w) : ℤ))

def endpointsDelta [DecidableEq A] (h : ℕ) (xs : List (Column A I)) : Imbalance A I h :=
  fun i w =>
    (if (xs.take h).map (fun x => x i) = List.ofFn w then 1 else 0) -
    (if (lastColumns h xs).map (fun x => x i) = List.ofFn w then 1 else 0)

noncomputable def contextMass (p : Column A I → ℝ) (s : Context A I h) : ℝ :=
  ∏ j : Fin h, p (fun i => s i j)

noncomputable def imbalanceLaw [Fintype A] [Fintype I] [DecidableEq A]
    (p : Column A I → ℝ) (d : Imbalance A I h) : ℝ := by
  classical
  exact ∑ s : Context A I h, ∑ t : Context A I h,
    if contextDelta s t = d then contextMass p s * contextMass p t else 0

noncomputable def possibleImbalances [Fintype A] [Fintype I] [DecidableEq A]
    (h : ℕ) : Finset (Imbalance A I h) := by
  classical
  exact (Finset.univ : Finset (Context A I h × Context A I h)).image
    (fun st => contextDelta st.1 st.2)

noncomputable def freeMean [Fintype A] [Fintype I] (p : Column A I → ℝ)
    {a : A} (j : FreeCoordinate A I a h) : ℝ :=
  ∏ b : Fin (h+1), marginal p j.1 (j.2.1 b)

def indicator [DecidableEq A] {a : A} (xs : List (Column A I)) (l : ℕ)
    (j : FreeCoordinate A I a h) : ℝ :=
  if ((xs.drop l).take (h+1)).map (fun x => x j.1) = List.ofFn j.2.1 then 1 else 0

noncomputable def lagCov [Fintype A] [Fintype I] [DecidableEq A] {a : A}
    (p : Column A I → ℝ) (t : ℕ) (i j : FreeCoordinate A I a h) : ℝ := by
  classical
  exact ∑ x : Alignment A I (h+1+t),
    (∏ l : Fin (h+1+t), p (x l)) *
      (indicator (List.ofFn x) 0 i - freeMean p i) *
      (indicator (List.ofFn x) t j - freeMean p j)

noncomputable def limitingCov [Fintype A] [Fintype I] [DecidableEq A]
    (p : Column A I → ℝ) (a : A) (h : ℕ) :
    Matrix (FreeCoordinate A I a h) (FreeCoordinate A I a h) ℝ :=
  fun i j => lagCov p 0 i j +
    ∑ t ∈ Finset.Icc 1 h, (lagCov p t i j + lagCov p t j i)

noncomputable def gaussianDensity {J : Type} [Fintype J] [DecidableEq J]
    (c : Matrix J J ℝ) (x : J → ℝ) : ℝ :=
  Real.exp (-(∑ i, x i * ((c⁻¹).mulVec x) i)/2) /
    ((2 * Real.pi) ^ ((Fintype.card J : ℝ) / 2) * Real.sqrt c.det)

noncomputable def exactTV [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (p q : Column A I → ℝ) (a : A) (h : ℕ) : ℝ :=
  (∑ d ∈ possibleImbalances (A := A) (I := I) h, ∫ x : FreeCoordinate A I a h → ℝ,
    |imbalanceLaw p d * gaussianDensity (limitingCov p a h) x -
      imbalanceLaw q d * gaussianDensity (limitingCov q a h) x|) / 2

end KmerOverlap
