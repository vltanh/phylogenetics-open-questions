import NestedGaps.Defs

open scoped BigOperators

set_option autoImplicit false

namespace NestedGapsChallenge

open NestedGaps

/-- Theorem 1. Complete characterization at the affine pair bound. -/
theorem exact_at_pair_bound {a : Type} {n : ℕ} (words : Fin n → List a)
    (ref : Fin n) (hlong : ∀ i, (words i).length ≤ (words ref).length)
    (cost : Affine a) (hcost : Strict cost)
    (weight : Fin n → Fin n → ℝ) (hweight : ∀ i j, i < j → 0 < weight i j)
    (A : Alignment a n) :
    (Valid words A ∧ score cost weight A = upper cost weight words) ↔
      ∃ x, NestedStarts words ref x ∧ A = place words ref x := by
  sorry

/-- Theorem 2, the least and greatest feasible start envelopes. -/
theorem start_envelopes {k : ℕ} (g lo hi : Fin (k+1) → ℤ) (hg : StrictMono g) :
    (∃ x, Feasible g lo hi x) ↔ ∀ j, lowEnvelope g lo j ≤ highEnvelope g hi j := by
  sorry

/-- Theorem 2, the attainable starts at any one coordinate. -/
theorem projection_is_interval {k : ℕ} (g lo hi : Fin (k+1) → ℤ)
    (hg : StrictMono g) (hex : ∃ x, Feasible g lo hi x)
    (j : Fin (k+1)) (s : ℤ) :
    (∃ x, Feasible g lo hi x ∧ x j = s) ↔
      lowEnvelope g lo j ≤ s ∧ s ≤ highEnvelope g hi j := by
  sorry

/-- Feasible placements are connected through single-group unit moves. -/
theorem nested_move_connectivity {k : ℕ} (g lo hi : Fin k → ℤ)
    (hg : StrictMono g) (x y : {x // Feasible g lo hi x}) :
    Relation.ReflTransGen (fun a b : {x // Feasible g lo hi x} => OneMove a.1 b.1) x y := by
  sorry

/-- Theorem 3. Number of nested pure-repeat placements with at least one positive gap. -/
theorem pure_repeat_count {N k : ℕ} (g : Fin (k+1) → ℕ)
    (hg : StrictMono g) (hpos : 0 < g 0) (hcap : g (Fin.last k) ≤ N) :
    pureCount (N := N) g =
        (N-g (Fin.last k)+1) * ∏ i : Fin k, (g i.succ-g i.castSucc+1) := by
  sorry

/-- Forward times backward is the unnormalized weighted marginal at the selected start. -/
theorem weighted_marginal (N k : ℕ) (g : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (j : Fin (k+1)) (s : Fin (N+1)) :
    forward N g w j.val s.val * backward N g w (k-j.val) j.val s.val =
      sumAt N k g w j s := by
  sorry

/-- Identical observation laws give the uniform-prior exact-placement bound. -/
theorem indistinguishable_placement {P O : Type} [Fintype P] [Fintype O] [Nonempty P]
    (observed : O → ℝ) (hnorm : ∑ o, observed o = 1)
    (decision : O → P → ℝ) (hdecision : ∀ o, ∑ p, decision o p = 1) :
    (∑ p, ∑ o, observed o * decision o p) / (Fintype.card P : ℝ) =
      1 / (Fintype.card P : ℝ) := by
  sorry

end NestedGapsChallenge
