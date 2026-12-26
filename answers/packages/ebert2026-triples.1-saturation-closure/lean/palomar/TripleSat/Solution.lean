module

public import TripleSat.Main

@[expose] public section

namespace TripleSatChallenge

open TripleSat

theorem least_final {n : ℕ} {B Q : Rel n} {F : Set (Triple n)}
    (h : Final B F Q) :
    Model B F Q ∧ ∀ D, Model B F D → Incl Q D := by
  exact TripleSat.least_final h

theorem order_independent {n : ℕ} (R F : Set (Triple n)) (Q T : Rel n)
    (q : Final (seed R) F Q) (t : Final (seed R) F T) : Q = T := by
  exact TripleSat.order_independent R F Q T q t

end TripleSatChallenge
