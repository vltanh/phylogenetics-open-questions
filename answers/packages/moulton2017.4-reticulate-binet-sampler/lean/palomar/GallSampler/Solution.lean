module
public import GallSampler.Results
@[expose] public noncomputable section
namespace GallSamplerChallenge
open GallSampler

theorem uniform_quotient {D C : Type} [Fintype D] [Fintype C] [Nonempty C]
    (f : D → C) (m : ℕ) (hm : 0 < m)
    (hf : ∀ c, Nat.card {d : D // f d = c} = m) (c : C) :
    (Nat.card {d : D // f d = c} : ℚ) / Fintype.card D = 1 / (Fintype.card C : ℚ) :=
  GallSampler.uniform_quotient f m hm hf c

theorem trace_uniform (t : Trace) : t.prob = 1 / (t.count : ℚ) :=
  GallSampler.trace_uniform t

theorem stratum_mass_of_count {A : Counts} (n : ℕ)
    (weight : ℕ × ℕ → ℕ) (support : Finset (ℕ × ℕ)) (s : ℕ × ℕ)
    (hs : s ∈ support) (hcount : 0 < A n s.1 s.2) (hweight : 0 < weight s) :
    (A n s.1 s.2 : ℚ) * pointMass A n weight support s =
      (weight s : ℚ) / (∑ t ∈ support, weight t : ℕ) :=
  GallSampler.stratum_mass_of_count n weight support s hs hcount hweight

end GallSamplerChallenge
