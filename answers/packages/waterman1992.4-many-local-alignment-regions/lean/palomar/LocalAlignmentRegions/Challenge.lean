module
public import LocalAlignmentRegions.Defs
public section

namespace LocalAlignmentRegionsChallenge
open LocalAlignmentRegions Finset
open scoped Classical
variable {V E : Type} {src dst : E → V} {w : E → ℝ} {active : E → Prop}

theorem compact_formula {k : ℕ} (_hk : 1 ≤ k) (s : Scores k) (h : AnchorScores s) :
    (∃ path, Optimal s path) ∧
    (∀ path, Optimal s path →
      value s path = compactScore s ∧ pairCount path none none = (pairs k).length + 1) := by
  sorry

theorem every_subset_has_cell {k : ℕ} (_hk : 1 ≤ k) (S : Finset (Fin k × Fin k))
    (_ordered : ∀ p ∈ S, p.1 ≤ p.2) :
    (∃ s, ScoreCell S s) ∧
    ∀ s, ScoreCell S s →
      ∃ path, Optimal s path ∧ Selects S path ∧
        ∀ other, Optimal s other → SameSummary path other := by
  sorry

theorem openCell {k : ℕ} (S : Finset (Fin k × Fin k)) :
    IsOpen {s : {t : Scores k // ∀ a b, t a b = t b a} | ScoreCell S s.val} := by
  sorry

theorem input_lengths (k : ℕ) :
    (pairs k).length = k * (k + 1) / 2 ∧
    (leftWord k).length = 2 * (pairs k).length + 1 ∧
    (rightWord k).length = 2 * (pairs k).length + 1 := by
  sorry

theorem many_cells (k : ℕ) (_hk : 1 ≤ k) :
    ∃ f : Fin (2 ^ (k * (k + 1) / 2)) → Summary k,
      Function.Injective f ∧ ∀ h,
        ∃ S : Finset (Fin k × Fin k), (∀ p ∈ S, p.1 ≤ p.2) ∧
          (∃ s, ScoreCell S s) ∧
          (∀ s, ScoreCell S s →
            (∃ path, Optimal s path) ∧
            (∀ path, Optimal s path → summary path = f h)) := by
  sorry

theorem telescope {a b : V} {p : List E} (walk : Walk src dst a b p)
    (h : V → ℝ) (le : ∀ e, h (src e) + w e ≤ h (dst e)) :
    h a + weight w p ≤ h b ∧
    (h a + weight w p = h b ↔ ∀ e ∈ p, h (src e) + w e = h (dst e)) := by
  sorry

theorem certified {a b : V} {paths : Finset (List E)}
    (walk : ∀ p ∈ paths, Walk src dst a b p)
    (somePath : ∃ p ∈ paths, Uses active p)
    (h : V → ℝ) (cert : Certificate src dst w active h) :
    Exact paths w active := by
  sorry

theorem potentials (src dst : E → V) (a b : V)
    (tails : V → Finset (List E)) (nonempty : ∀ v, (tails v).Nonempty)
    (base : tails b = {[]}) (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (w : E → ℝ) (opt : ℝ) (upper : ∀ p ∈ tails a, weight w p ≤ opt) :
    ∃ h : V → ℝ, h b ≤ h a + opt ∧ ∀ e, h (src e) + w e ≤ h (dst e) := by
  sorry

theorem penalize {paths : Finset (List E)} {r : List E} (hr : r ∈ paths)
    (use : Uses active r) (ex : Exact paths w active) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ paths,
       weight (fun e => if active e then w e else w e + δ) p ≤ weight w r := by
  sorry

theorem recover (a b : V) (tails : V → Finset (List E))
    (nonempty : ∀ v, (tails v).Nonempty) (base : tails b = {[]})
    (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (walk : ∀ p ∈ tails a, Walk src dst a b p)
    (w : E → ℝ) (active : E → Prop)
    (support : ∀ e, active e ↔ ∃ p ∈ tails a, e ∈ p ∧ ∀ q ∈ tails a, weight w q ≤ weight w p) :
    Exact (tails a) w active := by
  sorry

theorem exactCell (a b : V) (tails : V → Finset (List E))
    (nonempty : ∀ v, (tails v).Nonempty) (base : tails b = {[]})
    (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (walk : ∀ p ∈ tails a, Walk src dst a b p)
    (w : E → ℝ) (active : E → Prop)
    (live : ∃ p ∈ tails a, Uses active p)
    (trim : ∀ e, active e → ∃ p ∈ tails a, e ∈ p ∧ Uses active p) :
    Exact (tails a) w active ↔ ∃ h, Certificate src dst w active h := by
  sorry

theorem closedCell (a b : V) (tails : V → Finset (List E))
    (nonempty : ∀ v, (tails v).Nonempty) (base : tails b = {[]})
    (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (walk : ∀ p ∈ tails a, Walk src dst a b p)
    (w : E → ℝ) (active : E → Prop)
    (trim : ∀ e, active e → ∃ p ∈ tails a, e ∈ p ∧ Uses active p) :
    (∀ p ∈ tails a, Uses active p → ∀ q ∈ tails a, weight w q ≤ weight w p) ↔
    ∃ h : V → ℝ, (∀ e, h (src e) + w e ≤ h (dst e)) ∧
      ∀ e, active e → h (src e) + w e = h (dst e) := by
  sorry

theorem trimEdges (a b : V) (paths : Finset (List E))
    (all : ∀ p, p ∈ paths ↔ Walk src dst a b p)
    (rank rev : V → ℕ) (inc : ∀ e, rank (src e) < rank (dst e))
    (dec : ∀ e, rev (dst e) < rev (src e)) (active : E → Prop) :
    (∀ e, active e → ∃ p ∈ paths, e ∈ p ∧ Uses active p) ↔
    (∀ e, active e → src e = a ∨ ∃ f, active f ∧ dst f = src e) ∧
    (∀ e, active e → dst e = b ∨ ∃ f, active f ∧ src f = dst e) := by
  sorry

theorem diagram (a b : V) (ab : a ≠ b) (tails : V → Finset (List E))
    (nonempty : ∀ v, (tails v).Nonempty) (base : tails b = {[]})
    (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (all : ∀ p, p ∈ tails a ↔ Walk src dst a b p)
    (rank rev : V → ℕ) (inc : ∀ e, rank (src e) < rank (dst e))
    (dec : ∀ e, rev (dst e) < rev (src e))
    (w : E → ℝ) (active : E → Prop) :
    (∀ e, active e ↔ ∃ p ∈ tails a, e ∈ p ∧ ∀ q ∈ tails a, weight w q ≤ weight w p) ↔
    (∃ e, active e) ∧
    (∀ e, active e → src e = a ∨ ∃ f, active f ∧ dst f = src e) ∧
    (∀ e, active e → dst e = b ∨ ∃ f, active f ∧ src f = dst e) ∧
    ∃ h, Certificate src dst w active h := by
  sorry

theorem strictSummary {k : ℕ} (s : Scores k) (h : AnchorScores s)
    (strict : ∀ i j, i ≤ j → s (some i) (some j) ≠ -2) :
    ∃ p, Optimal s p ∧ (∀ q, Optimal s q → SameSummary p q) ∧
      ∀ i j, i ≤ j → pairCount p (some i) (some j) =
        if -2 < s (some i) (some j) then 1 else 0 := by
  sorry

theorem tieCells (k : ℕ) :
    ∃ f : Fin (3 ^ (k * (k+1) / 2)) → Set (Alignment k),
      Function.Injective f ∧ ∀ i, ∃ s : Scores k, AnchorScores s ∧ f i = {p | Optimal s p} := by
  sorry

end LocalAlignmentRegionsChallenge
