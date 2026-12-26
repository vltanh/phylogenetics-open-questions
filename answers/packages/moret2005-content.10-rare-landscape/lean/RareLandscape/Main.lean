module

public import RareLandscape.Ranking
public import RareLandscape.ScalingShape

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]
variable (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)


/-- A common assignment of the time variables matches every supported polynomial. -/
theorem nni_polynomials (T1 T2 : Tree X V) (a b : V)
    (hab : NNIChoices P.topology T1 T2 a b) :
    ∀ z : Times V, NonnegTimes T1 z → ∃ w, NonnegTimes T2 w ∧ Length T2 w = Length T1 z ∧
      ∀ y ∈ SinglePatterns P, LeadingPoly T1 P.pi F.Q z y = LeadingPoly T2 P.pi F.Q w y :=
  nni_poly P F T1 T2 a b hab (nni_critical P F T1 T2 a b hab)

/-- Existence of a maximizing time vector at the optimal total length. -/
theorem attained_scale :
    ∃ z : Times V, NonnegTimes T z ∧
      (∀ y ∈ SinglePatterns P, 0 < LeadingPoly T P.pi F.Q z y) ∧
      CoeffMax P F T = CoeffScore P F T z ∧
      Length T z = K P F T / ExitRate P.pi F.Q := by
  obtain ⟨z,hz⟩ := maximizer_exists P F T
  exact ⟨z,hz.1.1,hz.1.2,coeff_value P F T _ hz,
    maximizer_length P F T (exit_pos P F (truth_nontrivial P)) _ hz⟩

end RareLandscapeProof
