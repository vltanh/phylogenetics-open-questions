module

public import QuartetBlob.PolygonDefs

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

def Around (a b c d : ℕ) := a < b ∧ b < c ∧ c < d

lemma cyclic (a b c d : Gap n) : Turn a b c d ↔
    Around a b c d ∨ Around b c d a ∨ Around c d a b ∨ Around d a b c := by
  unfold Turn between Around Gap
  split_ifs <;> omega

lemma spaced {a b c d : Gap n} (p : Turn a b c d) : Spaced a b c d := by
  rw [cyclic] at p
  unfold Around at p
  unfold Spaced
  unfold Gap at *
  omega

lemma swap_cross {a b c d : Gap n} (h : Turn a b c d) : Turn b c d a := by
  simp only [cyclic] at *
  tauto

lemma no_cross {a b c d : Gap n} (h : Turn a b c d) {e : Key n}
    (p : nontrivial e) : ¬ separates e a c b d := by
  rw [cyclic] at h
  unfold Around at h
  simp only [separates,halfOpenArc,ite_eq_left p.1.le]
  unfold Gap at *
  omega

lemma exchange (e : Key n) (a b c d : Gap n) :
    separates e a b c d ↔ separates e a b d c := by
  unfold separates
  tauto

lemma rev_pair (e : Key n) (a b c d : Gap n) :
    separates e a b c d ↔ separates e c d a b := by
  unfold separates
  tauto

lemma key_half {a b x : Gap n} (h : a < b) : halfOpenArc a b x ↔ a ≤ x ∧ x < b := by
  simp [halfOpenArc,h.le]

end QuartetBlobProof
