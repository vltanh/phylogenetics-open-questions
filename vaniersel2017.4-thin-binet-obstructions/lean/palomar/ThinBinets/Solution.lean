module

public import ThinBinets.Counting
public import ThinBinets.Asymptotic

@[expose] public section

namespace ThinBinetsChallenge

open ThinBinets Filter Topology

theorem moment_identity {ι : Type} [Fintype ι] (a : ℝ) (y : Word ι) :
    (∑ x : Word ι, a ^ agreement x y) = (a + 2) ^ Fintype.card ι := by
  exact ThinBinets.moment_identity a y

theorem bad_count_bound {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ) :
    ((Finset.univ.filter (fun x : Word ι => ∃ c, k ≤ agreement x (f c))).card : ℝ) *
      a ^ k ≤ (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι := by
  exact ThinBinets.bad_count_bound f a ha k

theorem finite_obstruction {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ)
    (h : (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι <
      3 ^ Fintype.card ι * a ^ k) :
    ∃ x : Word ι, ∀ c, agreement x (f c) < k := by
  exact ThinBinets.finite_obstruction f a ha k h

theorem read_encode {n : ℕ} (t : Expr n) (rest : List (Token n)) :
    readStack (t.encode ++ rest) = t :: readStack rest := by
  exact ThinBinets.read_encode t rest

theorem encode_length {n : ℕ} (t : Expr n) :
    t.encode.length + 1 = 2 * t.leafCount := by
  exact ThinBinets.encode_length t

theorem expression_is_encoded {n : ℕ} (t : Expr n) (ht : t.leafCount = n) :
    ∃ c : Code n, decodeProfile c = t.profile := by
  exact ThinBinets.expression_is_encoded t ht

theorem code_card (n : ℕ) :
    Fintype.card (Code n) = (n + 2) ^ (2 * n - 1) := by
  exact ThinBinets.code_card n

theorem binet_obstruction (n k : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (h : (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) *
      (a + 2) ^ Fintype.card (Pair n) <
      3 ^ Fintype.card (Pair n) * a ^ k) :
    ∃ x : Word (Pair n), ∀ t : Expr n, t.leafCount = n →
      agreement x t.profile < k := by
  exact ThinBinets.binet_obstruction n k a ha h

theorem momentGap_pos {ε : ℝ} (hε : 0 < ε) : 0 < momentGap ε := by
  exact ThinBinets.momentGap_pos hε

theorem prefix_entropy_eventually_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
        δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  exact ThinBinets.prefix_entropy_eventually_lt hδ

theorem power_certificate_of_entropy (n N k : ℕ) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hk : ((1 / 3 : ℝ) + ε) * (N : ℝ) ≤ k)
    (he : (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
      (N : ℝ) * momentGap ε) :
    (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) * (3 + ε) ^ N <
      3 ^ N * (1 + ε) ^ k := by
  exact ThinBinets.power_certificate_of_entropy n N k hn hε hk he

theorem asymptotic_third_obstruction {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ x : Word (Pair n),
      ∀ t : Expr n, t.leafCount = n →
        (agreement x t.profile : ℝ) <
          ((1 / 3 : ℝ) + ε) * (Fintype.card (Pair n) : ℝ) := by
  exact ThinBinets.asymptotic_third_obstruction hε

end ThinBinetsChallenge
