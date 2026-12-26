module

public import RareLandscape.Main

@[expose] public section

namespace RareLandscapeChallenge

open RareLandscape Filter
open scoped Topology

theorem two_state_cost {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (T : Tree X V) (d : S → S → ℝ) (hd : IsDistance d)
    (side : X → Bool) (g h : S) :
    Parsimony T d (fun x => if side x then h else g) =
      d g h * (CutCost T side : ℝ) := by
  exact RareLandscapeProof.two_state_cost T d hd side g h

theorem mean_parsimony {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (T : Tree X V) (d : S → S → ℝ)
    (hd : IsDistance d) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε, 0 < ε → ε < δ →
      |MeanParsimony P T d ε - MeanParsimony P P.topology d ε -
        ε * ParsimonySlope P T d| ≤ C * ε ^ 2 := by
  exact RareLandscapeProof.mean_parsimony P T d hd

theorem shortest_polynomial {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi)
    (T : Tree X V) (y : Pattern X S) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε z,
      0 < ε → ε < δ → (∀ e ∈ T.arcs, 0 ≤ z e ∧ z e ≤ B) →
      |FittedLaw P F T (fun e => ε * z e) y -
        ε ^ MinCount T F.Q y * LeadingPoly T P.pi F.Q z y| ≤
        C * ε ^ (MinCount T F.Q y + 1) := by
  exact RareLandscapeProof.shortest_polynomial P F T y B hB

theorem competitive_lengths {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (hs : 2 ≤ Fintype.card S) (_hx : 4 ≤ Fintype.card X) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε t,
      0 < ε → ε < δ → ValidTime P F T ε t →
      FitScore P F T ε (fun _ => ε) - ε ≤ FitScore P F T ε t →
      Length T t ≤ C * ε := by
  exact RareLandscapeProof.competitive_lengths P F T hs

theorem profile_expansion {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (_hs : 2 ≤ Fintype.card S) (_hx : 4 ≤ Fintype.card X) :
    Tendsto (fun ε =>
      (Profile P F T ε - C0 P - ε * K P F T * Real.log ε) / ε)
      RightZero (𝓝 (C1 P + CoeffMax P F T)) := by
  exact RareLandscapeProof.profile_expansion P F T

theorem total_length {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (_hs : 2 ≤ Fintype.card S) (_hx : 4 ≤ Fintype.card X)
    (t : ℝ → Times V) (ht : NearOptimal P F T t) :
    Tendsto (fun ε => Length T (t ε) / ε)
      RightZero (𝓝 (K P F T / ExitRate P.pi F.Q)) := by
  exact RareLandscapeProof.total_length P F T t ht

theorem nni_tie {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T1 T2 : Tree X V)
    (_hs : 2 ≤ Fintype.card S) (_hx : 4 ≤ Fintype.card X)
    (a b : V) (hab : NNIChoices P.topology T1 T2 a b) :
    K P F T1 = K P F T2 ∧ CoeffMax P F T1 = CoeffMax P F T2 ∧
    ∀ T, T = T1 ∨ T = T2 → ∀ e ∈ T.arcs, Undirected a b e.1 e.2 →
      ∀ t : ℝ → Times V, NearOptimal P F T t →
      Tendsto (fun ε => t ε e / ε) RightZero (𝓝 0) := by
  exact RareLandscapeProof.nni_tie P F T1 T2 a b hab

theorem fit_const_gap {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (hs : 2 ≤ Fintype.card S)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : Times V, NonnegTimes T t → δ ≤ Length T t →
      (∑ g, FittedLaw P F T t (fun _ => g)) ≤ 1 - c := by
  exact RareLandscapeProof.fit_const_gap P F T hs δ hδ

theorem K_cut {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) :
    K P F T = ∑ e ∈ P.topology.arcs, P.scale e *
      (∑ g, ∑ h, P.pi g * P.generator e g h * (JumpDistance F.Q g h : ℝ)) * EdgeCut P T e := by
  exact RareLandscapeProof.K_cut P F T

theorem K_sub_truth {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) :
    K P F T - K P F P.topology =
      ParsimonySlope P T (fun g h => (JumpDistance F.Q g h : ℝ)) := by
  exact RareLandscapeProof.K_sub_truth P F T

theorem K_lower {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) :
    (∑ e ∈ P.topology.arcs, P.scale e * ExitRate P.pi (P.generator e)) ≤ K P F T := by
  exact RareLandscapeProof.K_lower P F T

theorem K_pos {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) : 0 < K P F T := by
  exact RareLandscapeProof.K_pos P F T

theorem near_exists {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) : ∃ t : ℝ → Times V, NearOptimal P F T t := by
  exact RareLandscapeProof.near_exists P F T

theorem attained_scale {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) :
    ∃ z : Times V, NonnegTimes T z ∧
      (∀ y ∈ SinglePatterns P, 0 < LeadingPoly T P.pi F.Q z y) ∧
      CoeffMax P F T = CoeffScore P F T z ∧
      Length T z = K P F T / ExitRate P.pi F.Q := by
  exact RareLandscapeProof.attained_scale P F T

theorem simplex_max {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) :
    let G := fun z => ∑ y ∈ SinglePatterns P,
      Weight P y * Real.log (LeadingPoly T P.pi F.Q z y)
    let ok := fun z => NonnegTimes T z ∧ Length T z = 1 ∧
      ∀ y ∈ SinglePatterns P, 0 < LeadingPoly T P.pi F.Q z y
    ∃ u, ok u ∧ (∀ v, ok v → G v ≤ G u) ∧
      CoeffMax P F T = K P F T * (Real.log (K P F T / ExitRate P.pi F.Q) - 1) + G u := by
  exact RareLandscapeProof.simplex_max P F T

theorem cluster_sequence {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (x : ℕ → ℝ) (hx : Tendsto x atTop RightZero)
    (t : ℕ → Times V) (hv : ∀ᶠ i in atTop, ValidTime P F T (x i) (t i))
    (hg : Tendsto (fun i => (Profile P F T (x i) - FitScore P F T (x i) (t i)) / x i)
      atTop (𝓝 0)) (w : Times V)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => t i e / x i) atTop (𝓝 (w e))) :
    NonnegTimes T w ∧ (∀ y ∈ SinglePatterns P, 0 < LeadingPoly T P.pi F.Q w y) ∧
      CoeffMax P F T = CoeffScore P F T w ∧
      Length T w = K P F T / ExitRate P.pi F.Q := by
  exact RareLandscapeProof.cluster_sequence P F T x hx t hv hg w hz

theorem profile_equal_K {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (U : Tree X V) (hK : K P F T = K P F U) :
    Tendsto (fun ε => (Profile P F T ε - Profile P F U ε) / ε)
      RightZero (𝓝 (CoeffMax P F T - CoeffMax P F U)) := by
  exact RareLandscapeProof.profile_equal_K P F T U hK

theorem profile_strict {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (U : Tree X V)
    (h : K P F T < K P F U ∨
      K P F T = K P F U ∧ CoeffMax P F U < CoeffMax P F T) :
    ∀ᶠ ε in RightZero, Profile P F U ε < Profile P F T ε := by
  exact RareLandscapeProof.profile_strict P F T U h

theorem strict_of_cut {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (d : S → S → ℝ) (hd : IsDistance d)
    (hm : ∃ e ∈ P.topology.arcs, 1 < EdgeCut P T e) :
    ∀ᶠ ε in RightZero, MeanParsimony P P.topology d ε < MeanParsimony P T d ε ∧
      Profile P F T ε < Profile P F P.topology ε := by
  exact RareLandscapeProof.strict_of_cut P F T d hd hm

theorem nni_penalty {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (T : Tree X V) (T1 T2 : Tree X V) (a b : V)
    (hab : NNIChoices P.topology T1 T2 a b) (hT : T = T1 ∨ T = T2)
    (e : V × V) (he : e ∈ P.topology.arcs) (ha : Undirected a b e.1 e.2)
    (d : S → S → ℝ) :
    ParsimonySlope P T d = P.scale e * (∑ g, ∑ h, P.pi g * P.generator e g h * d g h) := by
  exact RareLandscapeProof.nni_penalty P T T1 T2 a b hab hT e he ha d

theorem nni_polynomials {S X V : Type*}
    [Fintype S] [Fintype X] [Fintype V] [DecidableEq S] [DecidableEq X] [DecidableEq V]
    (P : Truth S X V) (F : Fit S P.pi) (T1 T2 : Tree X V) (a b : V)
    (hab : NNIChoices P.topology T1 T2 a b) :
    ∀ z : Times V, NonnegTimes T1 z → ∃ w, NonnegTimes T2 w ∧ Length T2 w = Length T1 z ∧
      ∀ y ∈ SinglePatterns P, LeadingPoly T1 P.pi F.Q z y = LeadingPoly T2 P.pi F.Q w y := by
  exact RareLandscapeProof.nni_polynomials P F T1 T2 a b hab

end RareLandscapeChallenge
