import UniformSampling.Main

/-! The independent Challenge's exact statements, with proof terms from the
library. Reviewed draft only: no compilation or kernel check has been run. -/

namespace UniformSamplingChallenge

open UniformSampling

theorem rank_unrank (s : RankSpec) (z : Fin (specSize s)) :
    rank s (unrank s z) = z := by
  exact UniformSampling.rank_unrank s z

theorem unrank_rank (s : RankSpec) (x : Payload s) :
    unrank s (rank s x) = x := by
  exact UniformSampling.unrank_rank s x

theorem wordSpec_size (d q k m : ℕ) :
    specSize (wordSpec d q k m) = wordCount d q k m := by
  exact UniformSampling.wordSpec_size d q k m

theorem prefixCount_eq_sum (a : ℕ → ℕ) (m : ℕ) :
    prefixCount a m = ∑ j ∈ Finset.range m, a (j + 1) := by
  exact UniformSampling.prefixCount_eq_sum a m

theorem construction_cardinality (d n k : ℕ) :
    Nat.card (Payload (codeSpec d n k)) =
      allWordCount d (n - 1) k * n.factorial := by
  exact UniformSampling.construction_cardinality d n k

theorem constant_fibre_uniform {C X : Type*} [Fintype C] [Fintype X]
    (D : C → X) (f : ℕ) (hf : 0 < f)
    (h : ∀ x, Nat.card {c : C // D c = x} = f) (x : X) :
    pointMass D x = 1 / (Nat.card X : ℚ) := by
  exact UniformSampling.constant_fibre_uniform D f hf h x

theorem unrank_uniform (s : RankSpec) {X : Type*} [Fintype X]
    (D : Payload s → X) (f : ℕ) (hf : 0 < f)
    (h : ∀ x, Nat.card {c : Payload s // D c = x} = f) (x : X) :
    pointMass (fun z : Fin (specSize s) => D (unrank s z)) x =
      1 / (Nat.card X : ℚ) := by
  exact UniformSampling.unrank_uniform s D f hf h x

theorem mixture_weight_identity (n k c T : ℕ) (hk : k ≤ n - 1)
    (h : n.factorial * c = 2 ^ (n - k - 1) * T) :
    n.factorial * (2 ^ k * c) = 2 ^ (n - 1) * T := by
  exact UniformSampling.mixture_weight_identity n k c T hk h

theorem rational_activity_identity (a b : ℚ) (k K : ℕ) (hb : b ≠ 0)
    (hk : k ≤ K) :
    a ^ k * b ^ (K - k) = b ^ K * (a / b) ^ k := by
  exact UniformSampling.rational_activity_identity a b k K hb hk

theorem mixture_point_probability {I : Type*} [Fintype I]
    (T a w : I → ℚ) (s : ℚ) (hs : s ≠ 0)
    (h : ∀ i, w i = s * (T i * a i)) (i : I) (hT : T i ≠ 0) :
    (w i / (∑ j : I, w j)) * (1 / T i) =
      a i / (∑ j : I, T j * a j) := by
  exact UniformSampling.mixture_point_probability T a w s hs h i hT

end UniformSamplingChallenge
