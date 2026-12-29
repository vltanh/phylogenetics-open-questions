import MultistateRecovery.Counting
import MultistateRecovery.Recovery
open scoped Classical

namespace MultistateRecovery

open Finset

noncomputable section

variable {Ω : Type*} [Fintype Ω]

theorem probability_nonneg (P : FiniteLaw Ω) (event : Ω → Prop) :
    0 ≤ probability P event := by
  classical
  exact sum_nonneg fun ω _ => by split_ifs <;> simp [P.nonneg]

theorem probability_mono (P : FiniteLaw Ω) (first second : Ω → Prop)
    (h : ∀ ω, first ω → second ω) : probability P first ≤ probability P second := by
  classical
  apply sum_le_sum
  intro ω _
  by_cases ha : first ω
  · simp [ha, h ω ha]
  · by_cases hb : second ω <;> simp [ha, hb, P.nonneg]

theorem probability_or_le (P : FiniteLaw Ω) (first second : Ω → Prop) :
    probability P (fun ω => first ω ∨ second ω) ≤
      probability P first + probability P second := by
  classical
  unfold probability
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  by_cases ha : first ω <;> by_cases hb : second ω <;>
    simp [ha, hb] <;> linarith [P.nonneg ω]

theorem probability_exists_le {J : Type*} (P : FiniteLaw Ω) (s : Finset J)
    (event : J → Ω → Prop) :
    probability P (fun ω => ∃ j ∈ s, event j ω) ≤
      ∑ j ∈ s, probability P (event j) := by
  classical
  unfold probability
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro ω _
  by_cases hex : ∃ j ∈ s, event j ω
  · obtain ⟨j, hj, he⟩ := hex
    rw [if_pos ⟨j, hj, he⟩]
    have hsingle := Finset.single_le_sum
      (s := s) (f := fun j => if event j ω then P.weight ω else 0)
      (fun j _ => by split_ifs <;> simp [P.nonneg]) hj
    simpa [he] using hsingle
  · rw [if_neg hex]
    exact sum_nonneg fun j _ => by split_ifs <;> simp [P.nonneg]

theorem uniform_preimage {A : Type*} [Fintype A] (P : FiniteLaw Ω)
    (f : Ω → A) (hf : UniformMap P f) (event : Finset A) :
    probability P (fun ω => f ω ∈ event) = event.card / (Fintype.card A : ℝ) := by
  classical
  calc
    probability P (fun ω => f ω ∈ event)
        = ∑ a ∈ event, probability P (fun ω => f ω = a) := by
      unfold probability
      rw [sum_comm]
      apply sum_congr rfl
      intro ω _
      simp [eq_comm]
    _ = event.card / (Fintype.card A : ℝ) := by
      unfold UniformMap at hf
      simp [hf, div_eq_mul_inv]

theorem uniform_pair_bound {X : Type*} [Fintype X] {r : ℕ} (hr : 2 ≤ r)
    (P : FiniteLaw Ω) (f g : Ω → Character X r)
    (hpair : UniformMap P (fun ω => pairWord (f ω) (g ω))) :
    probability P (fun ω => SparsePair (f ω) (g ω)) ≤ pairBound r (Fintype.card X) := by
  classical
  have hrpos : 0 < r := by omega
  have hexact := uniform_preimage P (fun ω => pairWord (f ω) (g ω)) hpair
    (smallWords X (Fin r × Fin r) (2 * r - 1))
  have hexact' : probability P (fun ω => SparsePair (f ω) (g ω)) =
      ((smallWords X (Fin r × Fin r) (2 * r - 1)).card : ℝ) /
        ((r * r : ℕ) : ℝ) ^ Fintype.card X := by
    simpa [smallWords, SparsePair, Fintype.card_fun] using hexact
  have hden : (0 : ℝ) < ((r * r : ℕ) : ℝ) ^ Fintype.card X := by positivity
  have hcount : ((smallWords X (Fin r × Fin r) (2 * r - 1)).card : ℝ) ≤
      (coverConstant r : ℝ) * ((2 * r - 1 : ℕ) : ℝ) ^ Fintype.card X := by
    exact_mod_cast pair_count_upper (X := X) r hr
  have hdiv := div_le_div_of_nonneg_right hcount hden.le
  simpa [pairBound, div_pow, mul_div_assoc] using (hexact'.trans_le hdiv)

theorem anchor_normalization {r n m : ℕ} (hr : 0 < r) (hsize : r * m ≤ n) :
    (coverConstant r : ℝ) *
      ((2 : ℝ) ^ ((r - 1) * m) * (r : ℝ) ^ (n - r * m)) / (r : ℝ) ^ n =
      anchorBound r m := by
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hden : (r : ℝ) ^ n = ((r : ℝ) ^ r) ^ m * (r : ℝ) ^ (n - r * m) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hsize]
  rw [hden, pow_mul, anchorBound, div_pow]
  field_simp [hrne]
  <;> ring

theorem uniform_anchor_bound {X : Type*} [Fintype X] {r m : ℕ} (hr : 2 ≤ r)
    (P : FiniteLaw Ω) (f : Character X r) (g : Ω → Character X r)
    (hg : UniformMap P g) (hbalance : ∀ i, m ≤ classSize f i) :
    probability P (fun ω => SparsePair f (g ω)) ≤ anchorBound r m := by
  classical
  have hrpos : 0 < r := by omega
  have hexact := uniform_preimage P g hg (fixedSmall f)
  have hexact' : probability P (fun ω => SparsePair f (g ω)) =
      ((fixedSmall f).card : ℝ) / (r : ℝ) ^ Fintype.card X := by
    simpa [fixedSmall, Fintype.card_fun] using hexact
  have hden : (0 : ℝ) < (r : ℝ) ^ Fintype.card X := by positivity
  have hcount : ((fixedSmall f).card : ℝ) ≤ (coverConstant r : ℝ) *
      ((2 : ℝ) ^ ((r - 1) * m) * (r : ℝ) ^ (Fintype.card X - r * m)) := by
    exact_mod_cast anchor_count_upper hr f hbalance
  have hdiv := div_le_div_of_nonneg_right hcount hden.le
  have hnorm := anchor_normalization (n := Fintype.card X) (m := m) (by omega : 0 < r)
    (balanced_card_le f hbalance)
  exact hexact'.trans_le (hdiv.trans_eq hnorm)

theorem noisePairs_card (M : ℕ) : (noisePairs M).card = M.choose 2 := by
  simpa [noisePairs] using card_product_filter_lt (s := (univ : Finset (Fin M)))

/-- Pairwise independence of columns suffices; no joint independence is used. -/
theorem bad_sample_bound {X : Type*} [Fintype X] {r m M : ℕ} (hr : 2 ≤ r)
    (P : FiniteLaw Ω) (a b : Character X r) (noise : Fin M → Ω → Character X r)
    (hnoise : PairwiseUniformNoise P noise)
    (ha : ∀ i, m ≤ classSize a i) (hb : ∀ i, m ≤ classSize b i) :
    probability P (BadSample a b noise) ≤ failureBound r (Fintype.card X) m M := by
  classical
  have hanchor : probability P
      (fun ω => ∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) ≤
      (M : ℝ) * (2 * anchorBound r m) := by
    have hsum := probability_exists_le P (univ : Finset (Fin M))
      (fun i ω => SparsePair a (noise i ω) ∨ SparsePair b (noise i ω))
    have hterm : ∀ i : Fin M,
        probability P (fun ω => SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) ≤
          2 * anchorBound r m := by
      intro i
      have hx := probability_or_le P (fun ω => SparsePair a (noise i ω))
        (fun ω => SparsePair b (noise i ω))
      have h1 := uniform_anchor_bound hr P a (noise i) (hnoise.1 i) ha
      have h2 := uniform_anchor_bound hr P b (noise i) (hnoise.1 i) hb
      linarith
    calc
      probability P (fun ω => ∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω))
          ≤ ∑ i : Fin M, probability P
              (fun ω => SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) := by
        simpa using hsum
      _ ≤ ∑ _i : Fin M, 2 * anchorBound r m := sum_le_sum (fun i _ => hterm i)
      _ = (M : ℝ) * (2 * anchorBound r m) := by simp
  have hpairs : probability P
      (fun ω => ∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω)) ≤
      (M.choose 2 : ℝ) * pairBound r (Fintype.card X) := by
    calc
      probability P (fun ω => ∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω))
          ≤ ∑ ij ∈ noisePairs M, probability P
              (fun ω => SparsePair (noise ij.1 ω) (noise ij.2 ω)) :=
        probability_exists_le P (noisePairs M) _
      _ ≤ ∑ _ij ∈ noisePairs M, pairBound r (Fintype.card X) := by
        apply sum_le_sum
        intro ij hij
        have hne : ij.1 ≠ ij.2 := ne_of_lt (mem_filter.mp hij).2
        exact uniform_pair_bound hr P (noise ij.1) (noise ij.2) (hnoise.2 _ _ hne)
      _ = (M.choose 2 : ℝ) * pairBound r (Fintype.card X) := by simp [noisePairs_card]
  have hunion := probability_or_le P
    (fun ω => ∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω))
    (fun ω => ∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω))
  change probability P (fun ω =>
    (∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) ∨
    (∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω))) ≤ _
  unfold failureBound
  linarith

theorem no_bad_gives_separation {X : Type*} [Fintype X] {r K M : ℕ}
    (signal : Fin K → Character X r) (noise : Fin M → Ω → Character X r)
    (a b : Fin K) (hab : a ≠ b)
    (hsignal : ∀ i j, i ≠ j → SparsePair (signal i) (signal j)) (ω : Ω)
    (hgood : ¬ BadSample (signal a) (signal b) noise ω) :
    AnchorSeparated (sparseGraph (mixedColumns signal noise ω)) (signalSet K M)
      (Sum.inl a) (Sum.inl b) := by
  classical
  have hnanchor : ∀ j, ¬SparsePair (signal a) (noise j ω) ∧
      ¬SparsePair (signal b) (noise j ω) := by
    intro j
    constructor
    · intro hj
      exact hgood (Or.inl ⟨j, Or.inl hj⟩)
    · intro hj
      exact hgood (Or.inl ⟨j, Or.inr hj⟩)
  have hnpair : ∀ i j, i ≠ j → ¬SparsePair (noise i ω) (noise j ω) := by
    intro i j hij hsp
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hgood (Or.inr ⟨(i, j), by simp [noisePairs, hlt], hsp⟩)
    · exact hgood (Or.inr ⟨(j, i), by simp [noisePairs, hgt],
        (sparsePair_symm _ _).mp hsp⟩)
  refine ⟨by simp [signalSet], by simp [signalSet], by simpa using hab, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    rw [sparseGraph_adj]
    exact ⟨huv, hsignal i j (by simpa using huv)⟩
  · intro u hu v hv hadj
    cases u with
    | inl i => simp [signalSet] at hu
    | inr i =>
      cases v with
      | inl j => simp [signalSet] at hv
      | inr j =>
        obtain ⟨hne, hsp⟩ := (sparseGraph_adj _ _ _).mp hadj
        exact hnpair i j (by simpa using hne) hsp
  · intro v hv
    cases v with
    | inl i => simp [signalSet] at hv
    | inr i =>
      constructor
      · intro hadj
        have hsp := ((sparseGraph_adj _ _ _).mp hadj).2
        exact (hnanchor i).1 ((sparsePair_symm _ _).mp hsp)
      · intro hadj
        have hsp := ((sparseGraph_adj _ _ _).mp hadj).2
        exact (hnanchor i).2 ((sparsePair_symm _ _).mp hsp)

theorem no_bad_recovery {X : Type*} [Fintype X] {r K M : ℕ}
    (signal : Fin K → Character X r) (noise : Fin M → Ω → Character X r)
    (a b : Fin K) (hab : a ≠ b)
    (hsignal : ∀ i j, i ≠ j → SparsePair (signal i) (signal j)) (ω : Ω)
    (hgood : ¬ BadSample (signal a) (signal b) noise ω) :
    recovered (sparseGraph (mixedColumns signal noise ω)) = signalSet K M := by
  apply recovery_exact
  exact anchors_give_degree_separation _ _ _ _
    (no_bad_gives_separation signal noise a b hab hsignal ω hgood)

/-- Main finite-sample theorem for the actual observed-data degree procedure. -/
theorem recovery_probability {X : Type*} [Fintype X] {r K M m : ℕ} (hr : 2 ≤ r)
    (P : FiniteLaw Ω) (signal : Fin K → Character X r)
    (noise : Fin M → Ω → Character X r) (a b : Fin K) (hab : a ≠ b)
    (hsignal : ∀ i j, i ≠ j → SparsePair (signal i) (signal j))
    (hnoise : PairwiseUniformNoise P noise)
    (ha : ∀ i, m ≤ classSize (signal a) i)
    (hb : ∀ i, m ≤ classSize (signal b) i) :
    probability P (fun ω => recovered (sparseGraph (mixedColumns signal noise ω)) ≠
      signalSet K M) ≤ failureBound r (Fintype.card X) m M := by
  apply le_trans (probability_mono P _ (BadSample (signal a) (signal b) noise) ?_)
    (bad_sample_bound hr P (signal a) (signal b) noise hnoise ha hb)
  intro ω hfail
  by_contra hgood
  exact hfail (no_bad_recovery signal noise a b hab hsignal ω hgood)

end

end MultistateRecovery
