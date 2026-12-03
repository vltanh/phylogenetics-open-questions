import SimilarityMNJ.Defs

open scoped BigOperators

namespace SimilarityMNJChallenge
open SimilarityMNJ

theorem history_invariants {n : ℕ} (d : Matrix n) (s : State n)
    (hd : Coherent d) (h : Refines (initial d) s) :
    (∀ a ∈ s.roots, ∀ b ∈ s.roots, a ≠ b →
        s.dist a b = cross d a b - offset d a - offset d b) ∧
      s.settled = ∑ a ∈ s.roots, settledNode d a := by
  sorry

theorem partial_signature {n : ℕ} (anchor : Taxon n) (f g : Forest n)
    (hf : validForest f) (hg : validForest g)
    (hw : 4 ≤ f.card) (hz : 4 ≤ g.card)
    (hs : signature anchor f = signature anchor g) :
    profile f = profile g := by
  sorry

theorem joined_score {n : ℕ} (d : Matrix n) (s : State n) (a b : Node n)
    (hd : Coherent d) (h : Refines (initial d) s) (hp : pairAvailable s a b) :
    score (reduced s a b) =
      s.settled + (total s + qScore s a b / 2) / (s.roots.card - 2 : ℚ) := by
  sorry

theorem same_signature_same_options {n : ℕ} (anchor : Taxon n) (d : Matrix n)
    (s t : State n) (a b : Node n) (ε ρ : ℚ)
    (hd : Coherent d) (hs : Refines (initial d) s) (ht : Refines (initial d) t)
    (hw : t.roots.card = s.roots.card)
    (he : signature anchor s.roots = signature anchor t.roots)
    (hp : admissible s ε ρ a b) :
    ∃ u v, admissible t ε ρ u v ∧
      signature anchor (reduced s a b).roots = signature anchor (reduced t u v).roots ∧
      score (reduced s a b) = score (reduced t u v) := by
  sorry

theorem terminal_length {n : ℕ} (anchor : Taxon n) (d : Matrix n) (s t : State n)
    (hd : Coherent d) (hs : Refines (initial d) s) (ht : Refines (initial d) t)
    (hw : s.roots.card = 3) (hz : t.roots.card = 3)
    (he : signature anchor s.roots = signature anchor t.roots) :
    score s = score t := by
  sorry

theorem forced_first_cherries (h : ℕ) (s : State (2 * h))
    (hh : 4 ≤ h) (hw : h < s.roots.card)
    (hs : ZeroReach (initial (cherryMatrix h)) s)
    (a b : Node (2 * h)) :
    admissible s 0 0 a b ↔
      pairAvailable s a b ∧
        ∃ x y : Taxon (2 * h), a = Node.tip x ∧ b = Node.tip y ∧
          x.val / 2 = y.val / 2 := by
  sorry

theorem sharp_reference {n : ℕ} (anchor : Taxon n) (p r : Family n)
    (hn : 3 ≤ n) (hp : validSplitSet anchor p)
    (hr : validSplitSet anchor r) (hc : r.card = n - 3) :
    (∀ t : Family n, validSplitSet anchor t → t.card = n - 3 → p ⊆ t →
        2 * bad p r ≤ rf t r) ∧
    ∃ t : Family n, validSplitSet anchor t ∧ t.card = n - 3 ∧ p ⊆ t ∧
        rf t r = 2 * bad p r := by
  sorry

theorem completion_score_lower {n : ℕ} (d : Matrix n) (s t : State n)
    (minimum : Node n → ℚ) (hd : Coherent d) (hs : Refines (initial d) s)
    (ht : Refines s t) (hc : t.roots.card = 3)
    (hm : completionLower s minimum) :
    s.settled + (∑ a ∈ s.roots, minimum a) / 2 ≤ score t := by
  sorry

theorem farthest_first_half {n : ℕ} (d : Family n → Family n → ℚ)
    (pool option : Finset (Family n)) (k : ℕ) (prefix : ℕ → Finset (Family n))
    (r : ℚ) (hk : 2 ≤ k) (hsub : option ⊆ pool) (hsize : option.card = k)
    (hsym : ∀ a b, d a b = d b a) (hzero : ∀ a, d a a = 0)
    (hnonneg : ∀ a b, 0 ≤ d a b)
    (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (hff : farthestFirst d pool k prefix) (hsep : separation d option r) :
    separation d (prefix k) (r / 2) := by
  sorry

end SimilarityMNJChallenge
