module

public import ExpectedSubtrees.Reduction

@[expose] public section

namespace ExpectedSubtrees

theorem opposite_rankings {n : ℕ} (T : LeafTree n) :
    ∃ r s : Ranking n, (∀ a b, rank T a < rank T b →
      r.position a < r.position b ∧ s.position a < s.position b) ∧
    ∀ a b, a ≠ b → rank T a = rank T b →
      (r.position a < r.position b ↔ s.position b < s.position a) := by
  let p := rank T
  let q := p ∘ Fin.rev
  let cap := (n + 1) * ((T.address none).length + 1)
  have bnd (a : Fin n) : (n + 1) * p a + n < cap := by
    have h := Nat.mul_le_mul_left (n+1)
      (lcp_le_right (T.address (some a)) (T.address none))
    simp only [cap, Nat.mul_add, Nat.mul_one, p, rank]
    omega
  let r : Ranking n := ⟨cap, tieBreak p, fun a => by
    have := bnd a
    unfold tieBreak
    omega, tieBreak_injective _⟩
  let s : Ranking n := ⟨cap, fun a => tieBreak q a.rev, fun a => by
    have := bnd a
    simp only [tieBreak, q, Function.comp_apply, Fin.rev_rev]
    omega, (tieBreak_injective q).comp Fin.rev_injective⟩
  refine ⟨r,s,?_,?_⟩
  · intro a b hab
    refine ⟨tieBreak_lt p a b hab,tieBreak_lt q _ _ ?_⟩
    simpa only [q, Function.comp_apply, Fin.rev_rev] using hab
  · intro a b _ he
    simp only [r, s, tieBreak, q, Function.comp_apply, Fin.rev_rev, p, he, Fin.val_rev]
    omega

theorem paired_penalty {n : ℕ} (T : LeafTree n) (t : BetweenConstraint n)
    (r s : Ranking n) (hlt : ∀ a b, rank T a < rank T b →
      r.position a < r.position b ∧ s.position a < s.position b)
    (heq : ∀ a b, a ≠ b → rank T a = rank T b →
      (r.position a < r.position b ↔ s.position b < s.position a)) :
    let A := bit (Displays T (anchorQuery t.first t.middle))
    let B := bit (Displays T (anchorQuery t.middle t.first))
    let C := bit (Displays T (anchorQuery t.middle t.last))
    let D := bit (Displays T (anchorQuery t.last t.middle))
    let E := bit (Displays T (firstQuery t))
    let F := bit (Displays T (lastQuery t))
    let misses := bit (¬ Between r t) + bit (¬ Between s t)
    misses ≤ 9 - (2*A + 4*B + 3*C + 4*E + 5*F) ∧
    misses ≤ 8 - (A + 3*B + 3*C + D + 4*E + 4*F) := by
  classical
  have hd := end_queries_disjoint T t
  have ha : rank T t.first < rank T t.middle → rank T t.middle < rank T t.last →
      Displays T (firstQuery t) := by
    intro x y
    exact (rank_triplet_iff _ _ _ _ x.ne (lt_trans x y).ne y.ne).mpr ⟨x, lt_trans x y⟩
  have hb : rank T t.middle < rank T t.first → rank T t.middle < rank T t.last →
      ¬ Displays T (firstQuery t) := by
    intro x y he
    have eq₁ := lcp_of_lt (T.address (some t.middle)) (T.address (some t.first))
      (T.address none) x
    have eq₂ := lcp_of_lt (T.address (some t.middle)) (T.address (some t.last))
      (T.address none) y
    rw [lcp_comm] at eq₁
    have hh := he.1
    simp only [firstQuery] at hh
    omega
  have hc : rank T t.middle < rank T t.first → Displays T (lastQuery t) →
      rank T t.last < rank T t.middle := by
    intro x he
    have eq := lcp_of_lt (T.address (some t.middle)) (T.address (some t.first))
      (T.address none) x
    rw [lcp_comm] at eq
    have hle := lcp_lower (T.address (some t.last)) (T.address (some t.middle)) (T.address none)
    have hh := he.2
    simp only [lastQuery] at hh
    unfold rank
    omega
  have x₁ := hlt t.first t.middle
  have x₂ := hlt t.middle t.first
  have y₁ := hlt t.middle t.last
  have y₂ := hlt t.last t.middle
  have x₃ := heq _ _ t.first_middle
  have y₃ := heq _ _ t.middle_last
  have ne₁ := r.injective.ne t.first_middle
  have ne₂ := r.injective.ne t.middle_last
  have ne₃ := s.injective.ne t.first_middle
  have ne₄ := s.injective.ne t.middle_last
  have tight : (rank T t.first < rank T t.middle ∧ rank T t.middle < rank T t.last) ∨
      (rank T t.last < rank T t.middle ∧ rank T t.middle < rank T t.first) →
      Between r t ∧ Between s t := by
    unfold Between
    omega
  have tie : (rank T t.first = rank T t.middle ∧ rank T t.middle ≠ rank T t.last) ∨
      (rank T t.middle = rank T t.last ∧ rank T t.first ≠ rank T t.middle) →
      Between r t ∨ Between s t := by
    unfold Between
    omega
  have h0 : bit (¬ Between r t) + bit (¬ Between s t) ≤ 2 := by
    unfold bit
    split_ifs <;> norm_num
  have h1 (h : Between r t ∨ Between s t) :
      bit (¬ Between r t) + bit (¬ Between s t) ≤ 1 := by
    rcases h with h|h <;> simp [bit,h] <;> split <;> norm_num
  have h2 (h : Between r t ∧ Between s t) :
      bit (¬ Between r t) + bit (¬ Between s t) = 0 := by
    simp [bit,h.1,h.2]
  have endp : bit (Displays T (firstQuery t)) + bit (Displays T (lastQuery t)) ≤ 1 := by
    unfold bit
    split_ifs <;> norm_num
    exact hd ⟨by assumption,by assumption⟩
  have hn : 0 ≤ bit (Displays T (firstQuery t)) := by unfold bit; split <;> norm_num
  have hl : bit (Displays T (lastQuery t)) ≤ 1 := by unfold bit; split <;> norm_num
  have hfirst (h : Displays T (firstQuery t)) : bit (Displays T (firstQuery t)) = 1 :=
    by simp [bit,h]
  have hnot (h : ¬ Displays T (firstQuery t)) : bit (Displays T (firstQuery t)) = 0 :=
    by simp [bit,h]
  have hlast (h : ¬ Displays T (lastQuery t)) : bit (Displays T (lastQuery t)) = 0 :=
    by simp [bit,h]
  simp only [anchor_iff]
  have less {a b : ℕ} (h : a < b) : bit (a < b) = 1 ∧ bit (b < a) = 0 := by
    simp [bit,h,h.not_gt]
  have same {a b : ℕ} (h : a = b) : bit (a < b) = 0 ∧ bit (b < a) = 0 := by
    simp [bit,h]
  rcases lt_trichotomy (rank T t.first) (rank T t.middle) with x|x|x <;>
    rcases lt_trichotomy (rank T t.middle) (rank T t.last) with y|y|y
  · rw [(less x).1, (less x).2, (less y).1, (less y).2]
    constructor <;> linarith only [h0, endp, hn, hl, h2 (tight (by omega)), hfirst (ha x y)]
  · rw [(less x).1, (less x).2, (same y).1, (same y).2]
    constructor <;> linarith only [h0, endp, hn, hl, h1 (tie (by omega))]
  · rw [(less x).1, (less x).2, (less y).1, (less y).2]
    constructor <;> linarith only [h0, endp, hn, hl]
  · rw [(same x).1, (same x).2, (less y).1, (less y).2]
    constructor <;> linarith only [h0, endp, hn, hl, h1 (tie (by omega))]
  · rw [(same x).1, (same x).2, (same y).1, (same y).2]
    constructor <;> linarith only [h0, endp, hn, hl]
  · rw [(same x).1, (same x).2, (less y).1, (less y).2]
    constructor <;> linarith only [h0, endp, hn, hl, h1 (tie (by omega))]
  · rw [(less x).1, (less x).2, (less y).1, (less y).2]
    constructor <;> linarith only [h0, endp, hn, hl, hnot (hb x y), hlast (fun f => by have := hc x f; omega)]
  · rw [(less x).1, (less x).2, (same y).1, (same y).2]
    constructor <;> linarith only [h0, endp, hn, hl, h1 (tie (by omega)), hlast (fun f => by have := hc x f; omega)]
  · rw [(less x).1, (less x).2, (less y).1, (less y).2]
    constructor <;> linarith only [h0, endp, hn, hl, h2 (tight (by omega))]

theorem weighted_rounding {n k m : ℕ} (μ : Mixture n k)
    (f : Fin m → BetweenConstraint n) (L : Fin m → ℝ)
    (h : ∀ j, let t := f j
              let A := mass μ (anchorQuery t.first t.middle)
              let B := mass μ (anchorQuery t.middle t.first)
              let C := mass μ (anchorQuery t.middle t.last)
              let D := mass μ (anchorQuery t.last t.middle)
              let E := mass μ (firstQuery t)
              let F := mass μ (lastQuery t)
              9 - (2*A + 4*B + 3*C + 4*E + 5*F) ≤ 2 * L j ∨
              8 - (A + 3*B + 3*C + D + 4*E + 4*F) ≤ 2 * L j) :
    ∃ r : Ranking n, ∑ j, bit (¬ Between r (f j)) ≤ ∑ j, L j := by
  classical
  choose r s hs he using fun i => opposite_rankings (μ.tree i)
  have avg (j : Fin m) : ∑ i, μ.weight i *
      (bit (¬ Between (r i) (f j)) + bit (¬ Between (s i) (f j))) ≤ 2 * L j := by
    have hp i := paired_penalty (μ.tree i) (f j) (r i) (s i) (hs i) (he i)
    have b₅ := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (hp i).1 (μ.nonnegative i))
    have b₆ := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (hp i).2 (μ.nonnegative i))
    simp only [mul_sub, mul_add, mul_left_comm (μ.weight _) (2 : ℝ),
      mul_left_comm (μ.weight _) (3 : ℝ), mul_left_comm (μ.weight _) (4 : ℝ),
      mul_left_comm (μ.weight _) (5 : ℝ), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, μ.normalized, one_mul] at b₅ b₆ ⊢
    rcases h j with l|l
    · exact b₅.trans l
    · exact b₆.trans l
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun j _ => avg j)
  rw [Finset.sum_comm, ← Finset.mul_sum] at hi
  by_contra! bad
  obtain ⟨z,hz⟩ := positive_atom μ
  have lower : ∑ i, μ.weight i * (2 * ∑ j, L j) <
      ∑ i, ∑ j, μ.weight i *
        (bit (¬ Between (r i) (f j)) + bit (¬ Between (s i) (f j))) := by
    apply Finset.sum_lt_sum
    · intro i _
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (μ.nonnegative i)
      linarith [bad (r i), bad (s i)]
    · refine ⟨z, Finset.mem_univ _, ?_⟩
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_lt_mul_of_pos_left _ hz
      linarith [bad (r z), bad (s z)]
  rw [← Finset.sum_mul, μ.normalized, one_mul] at lower
  exact (not_lt_of_ge hi) lower

theorem uniform_rounding {n k m : ℕ} (μ : Mixture n k)
    (f : Fin m → BetweenConstraint n) (ε c : ℝ)
    (h : ∀ j, let t := f j
              1/2 - ε ≤ mass μ (anchorQuery t.first t.middle) ∧
              1/2 - ε ≤ mass μ (anchorQuery t.middle t.first) ∧
              1/2 - ε ≤ mass μ (anchorQuery t.middle t.last) ∧
              1/2 - ε ≤ mass μ (firstQuery t) ∧
              1/2 - ε ≤ mass μ (lastQuery t))
    (hc : c = 9 ∨ (c = 8 ∧ ∀ j, 1/2 - ε ≤ mass μ (anchorQuery (f j).last (f j).middle))) :
    ∃ r : Ranking n, ∑ j, bit (¬ Between r (f j)) ≤ (m : ℝ) * (c * ε) := by
  have R := weighted_rounding μ f (fun _ => c * ε)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at R
  apply R
  intro j
  obtain ⟨a,b,u,e,g⟩ := h j
  rcases hc with rfl|⟨rfl,d⟩
  · left; linarith
  · right; linarith [d j]

theorem constant_gap {n k m : ℕ} (μ : Mixture n k) (f : Fin m → BetweenConstraint n)
    (hm : 0 < m) (ε c : ℝ) (hε : c * ε < 1/48)
    (h : ∀ j, let t := f j
              1/2 - ε ≤ mass μ (anchorQuery t.first t.middle) ∧
              1/2 - ε ≤ mass μ (anchorQuery t.middle t.first) ∧
              1/2 - ε ≤ mass μ (anchorQuery t.middle t.last) ∧
              1/2 - ε ≤ mass μ (firstQuery t) ∧
              1/2 - ε ≤ mass μ (lastQuery t))
    (hc : c = 9 ∨ (c = 8 ∧ ∀ j, 1/2 - ε ≤ mass μ (anchorQuery (f j).last (f j).middle))) :
    ∃ r : Ranking n, ∑ j, bit (¬ Between r (f j)) < (m : ℝ) / 48 := by
  obtain ⟨r,hr⟩ := uniform_rounding μ f ε c h hc
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨r,hr.trans_lt ?_⟩
  simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left hε hpos

end ExpectedSubtrees
