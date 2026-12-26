import AnchorCorridor.Model

noncomputable section

namespace AnchorCorridor

theorem equal_pair_bound {Alphabet : Type*} [DecidableEq Alphabet] [Fintype Alphabet]
    (x y paired : List Alphabet)
    (hx : ∀ a, paired.count a ≤ x.count a)
    (hy : ∀ a, paired.count a ≤ y.count a) :
    paired.length ≤ equalCeiling x y := by
  sorry

theorem cap_by_composition (A D X Y finish : ℝ) (a b q k e : ℕ)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hat : D ≤ A)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hf : 0 ≤ finish)
    (hek : e ≤ k) (heq : e ≤ q) :
    finish * A ^ e * D ^ (k - e) * X ^ (a - k) * Y ^ (b - k) ≤
      likelihoodBound A D X Y finish a b q k := by
  sorry

theorem three_lengths_suffice (A D X Y finish : ℝ) (a b q k : ℕ)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hf : 0 ≤ finish)
    (hq : q ≤ min a b) (hk : k ≤ min a b) :
    likelihoodBound A D X Y finish a b q k ≤
      suffixEnvelope A D X Y finish a b q := by
  sorry

theorem gap_cap_factorization (A X Y finish : ℝ) (n m k : ℕ)
    (ha : 0 < A) (hk : k ≤ min n m) :
    finish * A ^ k * X ^ (n - k) * Y ^ (m - k) =
      gapCeiling A X Y finish n m (min n m - k) := by
  sorry

theorem extra_gap_budget (A X Y finish L : ℝ) (n m k R : ℕ)
    (ha : 0 < A) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hf : 0 ≤ finish)
    (hr : X * Y / A < 1) (hk : k ≤ min n m)
    (hscore : L ≤ finish * A ^ k * X ^ (n - k) * Y ^ (m - k))
    (hcut : gapCeiling A X Y finish n m (R + 1) < L) :
    min n m - k ≤ R := by
  sorry

variable {V : Type*} (G : WeightedGraph V) (start finish : V) (band : Set V)
variable (P U : V → ℝ) (B : ℝ)

theorem first_exit_bound (p : List V)
    (hstart : start ∈ band) (hp : Path G start finish p) (hout : ¬ Within band p)
    (hnP : ∀ v, 0 ≤ P v) (hnU : ∀ v, 0 ≤ U v)
    (hP : ValidPrefixCap G start band P) (hU : ValidSuffixCap G finish U)
    (hB : ValidExitCap G band P U B) :
    score G finish p ≤ B := by
  sorry

theorem global_best_in_corridor (p : List V)
    (hstart : start ∈ band) (hp : Path G start finish p) (hin : Within band p)
    (hnP : ∀ v, 0 ≤ P v) (hnU : ∀ v, 0 ≤ U v)
    (hP : ValidPrefixCap G start band P) (hU : ValidSuffixCap G finish U)
    (hB : ValidExitCap G band P U B) (hpass : B ≤ score G finish p)
    (hbest : ∀ q, Path G start finish q → Within band q →
      score G finish q ≤ score G finish p) :
    ∀ q, Path G start finish q → score G finish q ≤ score G finish p := by
  sorry

theorem mandatory_step (p : List V) (anchor : V × V → Prop) (L avoid : ℝ)
    (hstart : start ∈ band) (hp : Path G start finish p) (hopt : L ≤ score G finish p)
    (hnP : ∀ v, 0 ≤ P v) (hnU : ∀ v, 0 ≤ U v)
    (hP : ValidPrefixCap G start band P) (hU : ValidSuffixCap G finish U)
    (hB : ValidExitCap G band P U B)
    (havoid : ∀ q, Path G start finish q → Within band q →
      (∀ e ∈ steps q, ¬ anchor e) → score G finish q ≤ avoid)
    (hstrict : max B avoid < L) :
    ∃ e ∈ steps p, anchor e := by
  sorry

end AnchorCorridor
