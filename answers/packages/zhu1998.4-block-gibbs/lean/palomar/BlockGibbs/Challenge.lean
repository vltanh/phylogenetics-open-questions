module

public import BlockGibbs.Core

public section

namespace BlockGibbs

open scoped BigOperators

variable {α Ω : Type} [Fintype α] [Fintype Ω]

theorem column_normalized (M : Substitution α) (d : ℕ) (hd : 0 < d) :
    ∑ z : (Fin d → α), emission M (List.ofFn z) = 1 := by
  sorry

theorem singleton_emission (M : Substitution α) (a : α) :
    emission M [a] = background M a := by
  sorry

theorem pair_emission (M : Substitution α) (a b : α) :
    emission M [a, b] = M.joint a b := by
  sorry

theorem source_pair_specialization
    (M : Substitution α) (q : ℝ) (p : ℕ → ℝ) (count : ℕ → ℕ)
    (obs : Fin 2 → List α) (a : Alignment 2)
    (ha : legal (fun h => (obs h).length) a) :
    q * (p (blockCount a) / (count (blockCount a) : ℝ)) * likelihood M obs a =
      q * (p (blockCount a) / (count (blockCount a) : ℝ)) * sourceLikelihood M obs a := by
  sorry

theorem inflate_moves {r : ℕ} (n : Fin r → ℕ) (h : Fin r)
    (a : Alignment r) (ha : legal n a) :
    inflate h (moves h a) (complement h a) = some a := by
  sorry

theorem paths_bijective {r : ℕ} (n : Fin r → ℕ) (h : Fin r) (b : Alignment r)
    (p : List Move) (hp : admissiblePath n h b p) :
    ∃! a : Alignment r, legal n a ∧ complement h a = b ∧ moves h a = p := by
  sorry

theorem pair_complement_fixed {α : Type} (obs : Fin 2 → List α) (h : Fin 2)
    (a b : Alignment 2) (ha : legal (fun i => (obs i).length) a)
    (hb : legal (fun i => (obs i).length) b) : complement h a = complement h b := by
  sorry

theorem heat_bath_balance (w : Ω → ℝ) (related : Ω → Ω → Prop)
    [DecidableRel related] (equiv : Equivalence related) (x y : Ω) :
    w x * heatBath w related x y = w y * heatBath w related y x := by
  sorry

theorem heat_bath_row_sum (w : Ω → ℝ) (related : Ω → Ω → Prop) [DecidableRel related]
    (hweight : ∀ x, 0 < w x) (hrefl : ∀ x, related x x) (x : Ω) :
    ∑ y, heatBath w related x y = 1 := by
  sorry

theorem scan_balance {U : Type} [Fintype U] (p : U → ℝ) (w : Ω → ℝ)
    (rel : U → Ω → Ω → Prop) [∀ u, DecidableRel (rel u)]
    (equiv : ∀ u, Equivalence (rel u)) (x y : Ω) :
    w x * scan p w rel x y = w y * scan p w rel y x := by
  sorry

theorem scan_stationarity {U : Type} [Fintype U] (p : U → ℝ) (w : Ω → ℝ)
    (rel : U → Ω → Ω → Prop) [∀ u, DecidableRel (rel u)]
    (weights : ∑ u, p u = 1) (support : ∀ x, 0 < w x)
    (equiv : ∀ u, Equivalence (rel u)) (y : Ω) :
    ∑ x, w x * scan p w rel x y = w y := by
  sorry

end BlockGibbs
