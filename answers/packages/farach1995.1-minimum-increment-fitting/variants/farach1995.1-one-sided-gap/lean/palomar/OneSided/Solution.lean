import OneSided.Main

namespace OneSided

theorem gap {n m : ℕ} (hn : 2 ≤ n) (C : Clauses n m)
    (hc : Separated C) :
    (Satisfiable C ↔ Fits C 400) ∧ (Satisfiable C ↔ Fits C 402) :=
  gap_proof hn C hc

end OneSided
