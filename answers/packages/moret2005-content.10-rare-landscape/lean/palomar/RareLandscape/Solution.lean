module

public import RareLandscape.Main

@[expose] public section

namespace RareLandscapeChallenge

open RareLandscape Filter
open scoped Topology

variable {S X V : Type*}
variable [Fintype S] [Fintype X] [Fintype V]
variable [DecidableEq S] [DecidableEq X] [DecidableEq V]

/-- Lemma 1, min-cut cost for a two-state pattern in an arbitrary metric. -/
theorem two_state_cost (T : Tree X V) (d : S → S → ℝ) (hd : IsDistance d)
    (side : X → Bool) (g h : S) :
    Parsimony T d (fun x => if side x then h else g) =
      d g h * (CutCost T side : ℝ) := by
  exact RareLandscapeProof.two_state_cost T d hd side g h

/-- Theorem 2, the weighted cut expansion of expected parsimony. -/
theorem mean_parsimony (P : Truth S X V) (T : Tree X V) (d : S → S → ℝ)
    (hd : IsDistance d) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε, 0 < ε → ε < δ →
      |MeanParsimony P T d ε - MeanParsimony P P.topology d ε -
        ε * ParsimonySlope P T d| ≤ C * ε ^ 2 := by
  exact RareLandscapeProof.mean_parsimony P T d hd

/-- The finite-state shortest-history polynomial, uniform on bounded boxes. -/
theorem shortest_polynomial (P : Truth S X V) (F : Fit S P.pi)
    (T : Tree X V) (y : Pattern X S) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε z,
      0 < ε → ε < δ → (∀ e ∈ T.arcs, 0 ≤ z e ∧ z e ≤ B) →
      |FittedLaw P F T (fun e => ε * z e) y -
        ε ^ MinCount T F.Q y * LeadingPoly T P.pi F.Q z y| ≤
        C * ε ^ (MinCount T F.Q y + 1) := by
  exact RareLandscapeProof.shortest_polynomial P F T y B hB

/-- Theorem 3, every fit competitive with the all-short trial has length O(ε). -/
theorem competitive_lengths (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (hs : 2 ≤ Fintype.card S) (hx : 4 ≤ Fintype.card X) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε t,
      0 < ε → ε < δ → ValidTime P F T ε t →
      FitScore P F T ε (fun _ => ε) - ε ≤ FitScore P F T ε t →
      Length T t ≤ C * ε := by
  exact RareLandscapeProof.competitive_lengths P F T hs hx

/-- Theorem 3, the full ε coefficient of the population profile. -/
theorem profile_expansion (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (hs : 2 ≤ Fintype.card S) (hx : 4 ≤ Fintype.card X) :
    Tendsto (fun ε =>
      (Profile P F T ε - C0 P - ε * K P F T * Real.log ε) / ε)
      RightZero (𝓝 (C1 P + CoeffMax P F T)) := by
  exact RareLandscapeProof.profile_expansion P F T hs hx

/-- Theorem 3, the limit of the total fitted length at near-optimal scores. -/
theorem total_length (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (hs : 2 ≤ Fintype.card S) (hx : 4 ≤ Fintype.card X)
    (t : ℝ → Times V) (ht : NearOptimal P F T t) :
    Tendsto (fun ε => Length T (t ε) / ε)
      RightZero (𝓝 (K P F T / ExitRate P.pi F.Q)) := by
  exact RareLandscapeProof.total_length P F T hs hx t ht

/-- Corollary 4, the two NNI alternatives have the same displayed coefficients
    and their shared central arc vanishes at scale ε. -/
theorem nni_tie (P : Truth S X V) (F : Fit S P.pi) (T1 T2 : Tree X V)
    (hs : 2 ≤ Fintype.card S) (hx : 4 ≤ Fintype.card X)
    (a b : V) (hab : NNIChoices P.topology T1 T2 a b) :
    K P F T1 = K P F T2 ∧ CoeffMax P F T1 = CoeffMax P F T2 ∧
    ∀ T, T = T1 ∨ T = T2 → ∀ e ∈ T.arcs, Undirected a b e.1 e.2 →
      ∀ t : ℝ → Times V, NearOptimal P F T t →
      Tendsto (fun ε => t ε e / ε) RightZero (𝓝 0) := by
  exact RareLandscapeProof.nni_tie P F T1 T2 hs hx a b hab

end RareLandscapeChallenge
