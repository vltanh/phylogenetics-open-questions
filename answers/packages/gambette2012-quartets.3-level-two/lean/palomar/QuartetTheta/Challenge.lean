module

public import QuartetTheta.Transport
public import QuartetTheta.Templates

public section

open Relation QuartetTheta

namespace QuartetThetaChallenge

theorem quartet_two_terminal_replacement {V W : Type} (E : Adjacency V)
    (F : Adjacency W) (p q : V) (u v : W) (uv : ReflTransGen F u v)
    (vu : ReflTransGen F v u) (a b c d : V) :
    Quartet (expanded E F p q u v) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet (joined E p q) a b c d := by
  sorry

theorem quartet_diamond_replacement {V : Type} (E : Adjacency V) (p q a b c d : V) :
    Quartet (expanded E diamondEdge p q 0 1) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet (joined E p q) a b c d := by
  sorry

theorem anchor_profile_multiplicities :
    ((cells 6).filter (fun cell => (matchings cell).all (allows anchors))).length = 12 ∧
      (cells 6).all (fun cell => 2 ≤ ((matchings cell).filter (allows anchors)).length) = true := by
  sorry

theorem template_at_least_two :
    (cells 7).all (fun cell => 2 ≤ ((matchings cell).filter (allows template)).length) = true := by
  sorry

theorem template_unique_insertion :
    (candidateInsertions.filter fun candidate => (profile 7 template).all (allows candidate)) =
      [template] := by
  sorry

theorem variable_pair_constraint :
    allows ([6, 7], [2], [4]) (6, 2, 7, 4) = true ∧
      allows ([7, 6], [2], [4]) (6, 2, 7, 4) = true := by
  sorry

end QuartetThetaChallenge
