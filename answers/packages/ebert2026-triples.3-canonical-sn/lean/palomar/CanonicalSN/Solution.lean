module

public import CanonicalSN.Main

@[expose] public section

namespace CanonicalSNChallenge

open CanonicalSN

theorem comparison_iff_inside {n : ℕ} (B : Rel n) (p q : Pair n)
    (hp : Carrier B p) (hq : Carrier B q) : cl B p q ↔ inside p (leafClosure B q) := by
  exact CanonicalSN.comparison_iff_inside B p q hp hq

theorem survivor_iff {n : ℕ} (R : Set (Triple n)) (t : Triple n) (h : t ∈ R) :
    Displays (seed R) (cl (seed R)) t ↔ t.z ∉ SN R ∅ (low t) := by
  exact CanonicalSN.survivor_iff R t h

theorem dense_zero (n : ℕ) (hn : 4 ≤ n) :
    ∃ R : Set (Triple n), DenseThin R ∧ FailsX2 (seed R) ∧
      ∀ t ∈ R, ¬ Displays (seed R) (cl (seed R)) t := by
  exact CanonicalSN.dense_zero n hn

theorem forbidden_survivors {n : ℕ} (R F A : Set (Triple n)) (Q : Rel n)
    (hq : Final (seed R) F Q) (ha : leafFinal R F A) :
    (∀ t ∈ R, (Displays (seed R) Q t ↔ t.z ∉ SN R A (low t)) ∧
      (afterExtension R F Q t ↔ t.z ∉ SN R A (low t))) ∧
      ∀ t ∈ F, ¬ afterExtension R F Q t := by
  exact CanonicalSN.forbidden_survivors R F A Q hq ha

end CanonicalSNChallenge
