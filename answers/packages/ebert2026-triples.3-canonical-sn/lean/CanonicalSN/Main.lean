module

public import CanonicalSN.Defs

@[expose] public section

namespace CanonicalSN

/-- Lemma 1. The two columns describe the same leaf order. -/
theorem comparison_iff_inside {n : ℕ} (B : Rel n) (p q : Pair n)
    (hp : Carrier B p) (hq : Carrier B q) : cl B p q ↔ inside p (leafClosure B q) := by
  sorry

/-- Theorem 2. The source's LCA display in its canonical quotient is tested by an SN-set. -/
theorem survivor_iff {n : ℕ} (R : Set (Triple n)) (t : Triple n) (h : t ∈ R) :
    Displays (seed R) (cl (seed R)) t ↔ t.z ∉ SN R ∅ (low t) := by
  sorry

/-- Theorem 3. A zero bound even on dense thin input and with X2 genuinely violated. -/
theorem dense_zero (n : ℕ) (hn : 4 ≤ n) :
    ∃ R : Set (Triple n), DenseThin R ∧ FailsX2 (seed R) ∧
      ∀ t ∈ R, ¬ Displays (seed R) (cl (seed R)) t := by
  sorry

/-- Corollary 4. Every legal relation schedule and leaf schedule agree on all required triples. -/
theorem forbidden_survivors {n : ℕ} (R F A : Set (Triple n)) (Q : Rel n)
    (hq : Final (seed R) F Q) (ha : leafFinal R F A) :
    (∀ t ∈ R, (Displays (seed R) Q t ↔ t.z ∉ SN R A (low t)) ∧
      (afterExtension R F Q t ↔ t.z ∉ SN R A (low t))) ∧
      ∀ t ∈ F, ¬ afterExtension R F Q t := by
  sorry

end CanonicalSN
