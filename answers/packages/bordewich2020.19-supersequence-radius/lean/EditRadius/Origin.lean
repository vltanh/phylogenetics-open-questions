module

public import EditRadius.Span

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem output_origin {W : Word} {i j t c : ℕ} {A : Finset ℕ} {s : List Event}
    (hi : i ≤ j) (hj : j ≤ W.length) (hs : legal j A i s)
    (hit : (part W i j s)[t]? = some c) :
    (∃ e ∈ s, e.emit = some c) ∨
    ∃ u, W[u]? = some c ∧ u ≤ i+t+s.length ∧ i+t ≤ u+s.length := by
  sorry

theorem from_script {W : Word} {t c : ℕ} {A : Finset ℕ} {s : List Event}
    (hs : legal W.length A 0 s) (hit : (write 0 W s)[t]? = some c) :
    (∃ e ∈ s, e.emit = some c) ∨
    ∃ u, W[u]? = some c ∧ u ≤ t+s.length ∧ t ≤ u+s.length := by
  sorry

end EditRadius
