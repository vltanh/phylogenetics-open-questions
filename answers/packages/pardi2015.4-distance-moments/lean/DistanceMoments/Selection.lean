module

public import DistanceMoments.Reports
public import DistanceMoments.Bayes

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

/-- `thm:selection` A finite list of weighted networks compared using distance and Bayesian fit. -/
theorem Proof.selection {X I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {E H : I → Type} [∀ i, Fintype (H i)]
    (F : ∀ i, Switch (H i) → X × X → List (E i))
    (L : ∀ i, E i → ℝ) (p : ∀ i, H i → ℝ) (hp : ∀ i, Interior (p i))
    (record : Metric X → A) (decode : A → Metric X)
    (d : ∀ i s, decode (record (displayMetric (L i) (F i) s)) = displayMetric (L i) (F i) s)
    (η : ℝ) (hη : 0 < η) (u : η < 1) (base : A → ℝ) (hb : PositiveMass base)
    (π : I → ℝ) (t : ∀ i, 0 < π i) (i j : I) (n : ℕ) :
    let Z := fun k => displayMetric (L k) (F k)
    let R := fun k => reports η base record (p k) (Z k)
    let sameLaw := ∀ f : Metric X → ℝ,
      expect (p i) (fun s => f (Z i s)) = expect (p j) (fun s => f (Z j s))
    (sameLaw → risk (R i) (R i) = risk (R i) (R j) ∧
        ∀ x : Fin n → A, posterior π R x j / posterior π R x i = π j / π i) ∧
    (¬sameLaw → risk (R i) (R i) < risk (R i) (R j) ∧ affinity (R i) (R j) < 1 ∧
      (∑ x : Fin n → A, likelihood (R i) x * posterior π R x j) ≤
        Real.sqrt (π j / π i) * (affinity (R i) (R j))^n) := by
  intro Z R sameLaw
  have g (k) : PositiveMass (R k) := Proof.positive_reports record _ (hp k) (Z k) η hη u base hb
  have a := Proof.bayes R g π t i j n
  constructor
  · intro k
    have v : R i = R j :=
      (equal_reports u).mpr (funext fun y => k (fun D => if record D = y then 1 else 0))
    exact ⟨by rw [v],a.2.2.1 v⟩
  intro k
  have b : R i ≠ R j := fun r => k (report_law u r (d i) (d j))
  exact ⟨(Proof.brier _ _ (g i)).2 b,a.2.2.2 b⟩

end
end DistanceMoments
