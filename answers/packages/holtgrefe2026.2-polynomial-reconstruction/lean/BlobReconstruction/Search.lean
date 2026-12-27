module

public import BlobReconstruction.Inputs

@[expose] public noncomputable section

open BlobReconstruction Finset

namespace BlobReconstructionProof
theorem tree_centroid {V C : Type*} [Fintype V] (T : SimpleGraph V)
    (ht : T.IsTree) (S : Finset C) (place : C → V) :
    ∃ v, ∀ w, T.Adj v w →
      2 * (S.filter fun c => T.dist (place c) w < T.dist (place c) v).card ≤ S.card := by
  let _ : Nonempty V := ht.connected.nonempty
  let cost (v : V) := ∑ c ∈ S, T.dist (place c) v
  obtain ⟨v, _, hv⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨v, fun w hw => ?_⟩
  let favours (c : C) := T.dist (place c) w < T.dist (place c) v
  have move (c : C) : T.dist (place c) w + 2 * (if favours c then 1 else 0) =
      T.dist (place c) v + 1 := by
    have := ht.dist_eq_dist_add_one_of_adj (place c) hw
    unfold favours
    split <;> omega
  have hd : cost w + 2 * (S.filter favours).card = cost v + S.card := by
    have e := sum_congr (rfl : S = S) (fun c _ => move c)
    simpa only [cost, sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const,
      smul_eq_mul, mul_one] using e
  have hmin := hv w (mem_univ w)
  change 2 * (S.filter favours).card ≤ _
  omega

theorem side_median {C : Type*} (S : Finset C) (hs : S.Nonempty) (key : C → ℕ) :
    ∃ x ∈ S, 2 * (S.filter fun c => key c < key x).card ≤ S.card ∧
      2 * (S.filter fun c => key x < key c).card ≤ S.card := by
  let good (x : C) := S.card < 2 * (S.filter fun c => key c ≤ key x).card
  have ne : (S.filter good).Nonempty := by
    obtain ⟨y, hy, hm⟩ := exists_max_image S key hs
    refine ⟨y, mem_filter.mpr ⟨hy, ?_⟩⟩
    unfold good
    rw [filter_true_of_mem hm]
    have : 0 < S.card := card_pos.mpr hs
    omega
  obtain ⟨x, hx, hmin⟩ := exists_min_image _ key ne
  obtain ⟨hx, hg⟩ := mem_filter.mp hx
  unfold good at hg
  refine ⟨x, hx, ?_, ?_⟩
  · by_contra! h
    obtain ⟨y, hy, hm⟩ := exists_max_image _ key (card_pos.mp
      (show 0 < (S.filter fun c => key c < key x).card by omega))
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    have sub : (S.filter fun c => key c < key x) ⊆ S.filter fun c => key c ≤ key y :=
      fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, hm c hc⟩
    exact he.not_ge (hmin y (mem_filter.mpr ⟨hy, h.trans_le
      (Nat.mul_le_mul_left _ (card_le_card sub))⟩))
  · have h := card_filter_add_card_filter_not (s := S) fun c => key c ≤ key x
    simp only [not_le] at h
    omega

theorem adaptive_halving {C Q O : Type*} (S : Finset C) (hs : S.Nonempty)
    (allows : C → Q → O → Prop)
    [∀ q o, DecidablePred (fun c => allows c q o)]
    (halve : ∀ A ⊆ S, 1 < A.card → ∃ q, ∀ o, 2 * (A.filter fun c => allows c q o).card ≤ A.card) :
    ∃ t : Strategy C Q O, t.within (Nat.clog 2 S.card) ∧
      ∀ c ∈ S, ∀ oracle : Q → O, (∀ q, allows c q (oracle q)) → t.output oracle = c := by
  obtain ⟨defaultChoice, _⟩ := hs
  have go (k : ℕ) (A : Finset C) (ha : A ⊆ S) (small : A.card ≤ 2^k) :
      ∃ t : Strategy C Q O, t.within k ∧
        ∀ c ∈ A, ∀ oracle : Q → O, (∀ q, allows c q (oracle q)) → t.output oracle = c := by
    induction k generalizing A with
    | zero =>
      by_cases ne : A.Nonempty
      · obtain ⟨a, ha⟩ := ne
        exact ⟨.done a, trivial, fun c hc _ _ =>
          card_le_one.mp (by simpa using small) a ha c hc⟩
      exact ⟨.done defaultChoice, trivial, fun c hc => (ne ⟨c, hc⟩).elim⟩
    | succ k ih =>
      by_cases one : A.card ≤ 1
      · by_cases ne : A.Nonempty
        · obtain ⟨a, ha⟩ := ne
          exact ⟨.done a, trivial, fun c hc _ _ => card_le_one.mp one a ha c hc⟩
        exact ⟨.done defaultChoice, trivial, fun c hc => (ne ⟨c, hc⟩).elim⟩
      obtain ⟨q, hq⟩ := halve A ha (lt_of_not_ge one)
      rw [pow_succ] at small
      have step (o : O) := ih _ ((filter_subset (fun c => allows c q o) A).trans ha)
        (by have := hq o; omega)
      choose t ht good using step
      exact ⟨.ask q t, ht, fun c hc oracle hv =>
        good (oracle q) c (mem_filter.mpr ⟨hc, hv q⟩) oracle hv⟩
  exact go _ S (Subset.refl _) (Nat.le_pow_clog (by decide) _)
end BlobReconstructionProof
