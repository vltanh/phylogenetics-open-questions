module
public import GallSampler.Results
@[expose] public noncomputable section

namespace GallSamplerChallenge
open GallSampler

theorem counts_networks {A S Q : Counts} (h : recurrence A S Q) (n r b : ℕ) :
    A n r b = classCount n r b := by
  exact GallSampler.counts_networks h n r b

theorem counts_exist : ∃ A S Q : Counts, recurrence A S Q := by
  exact GallSampler.counts_exist

theorem uniform_quotient {D C : Type} [Fintype D] [Fintype C] [Nonempty C]
    (f : D → C) (m : ℕ) (hm : 0 < m)
    (hf : ∀ c, Nat.card {d : D // f d = c} = m) (c : C) :
    (Nat.card {d : D // f d = c} : ℚ) / Fintype.card D = 1 / (Fintype.card C : ℚ) := by
  exact GallSampler.uniform_quotient f m hm hf c

theorem trace_uniform (t : Trace) : t.prob = 1 / (t.count : ℚ) := by
  exact GallSampler.trace_uniform t

theorem stratum_mass {A S Q : Counts} (h : recurrence A S Q) (n : ℕ)
    (weight : ℕ × ℕ → ℕ) (support : Finset (ℕ × ℕ)) (s : ℕ × ℕ)
    (hs : s ∈ support) (hw : ∀ t ∈ support, 0 < weight t ∧ 0 < A n t.1 t.2) :
    (classCount n s.1 s.2 : ℚ) * pointMass A n weight support s =
      (weight s : ℚ) / (∑ t ∈ support, weight t : ℕ) := by
  exact GallSampler.stratum_mass h n weight support s hs hw

end GallSamplerChallenge
