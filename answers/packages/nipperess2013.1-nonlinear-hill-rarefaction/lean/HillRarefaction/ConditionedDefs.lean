module

public import HillRarefaction.PackedDefs

@[expose] public section

-- BEGIN SHARED CONDITIONED DEFINITIONS
namespace HillRarefaction

open scoped BigOperators

/-- Mark total sampled path length while retaining arbitrary real edge weights. -/
noncomputable def massMarkedTable (f : ℕ → ℕ → ℝ) (t : Tree ℕ) (m : ℕ) : Polynomial ℝ :=
  table (fun l k => Polynomial.monomial (l * k) (f l k)) t m

/-- Order one normalized by the actual sample mean root distance mass/m. -/
noncomputable def hillOneGeneral (t : Tree ℕ) (m : ℕ) (s : Finset (Obs t)) : ℝ :=
  Real.exp (energy (fun (l : ℕ) k => (l : ℝ) * m / mass t s * entropyTerm m k) t s)

/-- Condition on each attainable integer total path length, then sum its coefficient. -/
noncomputable def hillOneGeneralMoment (t : Tree ℕ) (m : ℕ) (r : ℝ) : ℝ :=
  (∑ a ∈ Finset.range (totalLength t * m + 1),
    (massMarkedTable
      (fun l k => Real.exp (r * ((l : ℝ) * m / a * entropyTerm m k))) t m).coeff a) /
    (population t).choose m

end HillRarefaction
-- END SHARED CONDITIONED DEFINITIONS
