module

public import CanonicalSN.Defs

public section

namespace CanonicalSN

open scoped BigOperators

theorem comparison_iff_inside {n : ℕ} (B : Rel n) (p q : Pair n)
    (hp : Carrier B p) (hq : Carrier B q) : cl B p q ↔ inside p (leafClosure B q) := by
  sorry

theorem survivor_iff {n : ℕ} (R : Set (Triple n)) (t : Triple n) (h : t ∈ R) :
    Displays (seed R) (cl (seed R)) t ↔ t.z ∉ SN R ∅ (low t) := by
  sorry

theorem augmented_survivor_iff {n : ℕ} (R A : Set (Triple n)) (t : Triple n) (h : t ∈ R) :
    Displays (augmentedSeed R A) (cl (augmentedSeed R A)) t ↔ t.z ∉ SN R A (low t) := by
  sorry

theorem augmented_comparison_iff {n : ℕ} (R A : Set (Triple n)) (p q : Pair n)
    (hp : Carrier (augmentedSeed R A) p) (hq : Carrier (augmentedSeed R A) q) :
    cl (augmentedSeed R A) p q ↔ inside p (SN R A q) := by
  sorry

theorem forbidden_activation_iff {n : ℕ} (R A : Set (Triple n)) (t : Triple n)
    (hs : allSupported R t) : enabled (cl (augmentedSeed R A)) t ↔ activeLeaf R A t := by
  sorry

theorem supported_forbidden_absent {n : ℕ} (R A : Set (Triple n)) (t : Triple n)
    (hs : allSupported R t) (terminal : ¬ activeLeaf R A t) :
    ¬ Displays (augmentedSeed R A) (cl (augmentedSeed R A)) t := by
  sorry

end CanonicalSN
