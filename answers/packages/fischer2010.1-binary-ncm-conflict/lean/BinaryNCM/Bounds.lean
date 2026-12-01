import BinaryNCM.Defs

namespace BinaryNCM

private theorem mix_le (t a b M : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ≤ M) (hb : b ≤ M) : (1-t)*a + t*b ≤ M := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ha),
    mul_nonneg ht0 (sub_nonneg.mpr hb)]

private theorem trans_bounds (u p : ℝ) (hu : u ≤ 1/2)
    (hp : 0 ≤ p ∧ p ≤ u) (x y : Bool) :
    0 ≤ trans p x y ∧ trans p x y ≤ 1 := by
  unfold trans
  split_ifs <;> constructor <;> linarith [hp.1, hp.2]

private theorem branch_nonneg (u p q r : ℝ) (hu : u ≤ 1/2)
    (hp : 0 ≤ p ∧ p ≤ u) (hq : 0 ≤ q ∧ q ≤ u)
    (hr : 0 ≤ r ∧ r ≤ u) (root a b : Bool) : 0 ≤ branch p q r root a b := by
  have hpa := (trans_bounds u p hu hp root a).1
  have hqb := (trans_bounds u q hu hq root b).1
  have hpna := (trans_bounds u p hu hp (!root) a).1
  have hqnb := (trans_bounds u q hu hq (!root) b).1
  have hr0 := hr.1
  have hr1 : 0 ≤ 1-r := by linarith [hr.2]
  unfold branch
  positivity

private theorem branch_le_one (u p q r : ℝ) (hu : u ≤ 1/2)
    (hp : 0 ≤ p ∧ p ≤ u) (hq : 0 ≤ q ∧ q ≤ u)
    (hr : 0 ≤ r ∧ r ≤ u) (root a b : Bool) : branch p q r root a b ≤ 1 := by
  have product_bound (s : Bool) : trans p s a * trans q s b ≤ 1 := by
    calc
      trans p s a * trans q s b ≤ 1 * trans q s b :=
        mul_le_mul_of_nonneg_right (trans_bounds u p hu hp s a).2
          (trans_bounds u q hu hq s b).1
      _ ≤ 1 := by simpa using (trans_bounds u q hu hq s b).2
  exact mix_le r _ _ 1 hr.1 (by linarith [hr.2]) (product_bound root)
    (product_bound (!root))

private theorem discord_product_le (u p q : ℝ) (hu : u ≤ 1/2)
    (hp : 0 ≤ p ∧ p ≤ u) (hq : 0 ≤ q ∧ q ≤ u)
    (root a b : Bool) (hab : a ≠ b) : trans p root a * trans q root b ≤ u := by
  have hpq : 0 ≤ p*q := mul_nonneg hp.1 hq.1
  cases root <;> cases a <;> cases b <;> simp_all [trans] <;> nlinarith [hp.2, hq.2]

/-- A discordant cherry has conditional probability at most u, in either root state. -/
private theorem branch_discord_le (u p q r : ℝ) (hu : u ≤ 1/2)
    (hp : 0 ≤ p ∧ p ≤ u) (hq : 0 ≤ q ∧ q ≤ u)
    (hr : 0 ≤ r ∧ r ≤ u) (root a b : Bool) (hab : a ≠ b) :
    branch p q r root a b ≤ u := by
  exact mix_le r _ _ u hr.1 (by linarith [hr.2])
    (discord_product_le u p q hu hp hq root a b hab)
    (discord_product_le u p q hu hp hq (!root) a b hab)

/-- A homogeneous cherry opposite the central state also has probability at most u. -/
private theorem branch_opposite_le (u p q r : ℝ) (hu : u ≤ 1/2)
    (hp : 0 ≤ p ∧ p ≤ u) (hq : 0 ≤ q ∧ q ≤ u)
    (hr : 0 ≤ r ∧ r ≤ u) (root a : Bool) (h : root ≠ a) :
    branch p q r root a a ≤ u := by
  have hu0 : 0 ≤ u := hp.1.trans hp.2
  have hsum : 0 ≤ 1-p-q := by linarith [hp.2, hq.2]
  have hmono := mul_nonneg (sub_nonneg.mpr hr.2) hsum
  have hprod := mul_nonneg hp.1 (sub_nonneg.mpr hq.2)
  have huq := mul_nonneg hu0 hq.1
  cases root <;> cases a <;> simp_all [branch, trans] <;> nlinarith

/-- A genuine probability, including contracted internal edges, is nonnegative. -/
theorem siteProbability_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2)
    (T : Topology) (c : PairChar) (p : EdgeParams) (hp : Admissible u p) :
    0 ≤ siteProbability T c p := by
  let l : ℝ := if leftActive T then p 5 else 0
  let r : ℝ := if rightActive T then p 6 else 0
  have hl : 0 ≤ l ∧ l ≤ u := by
    dsimp [l]
    split_ifs
    · exact hp 5
    · exact ⟨le_rfl, hu0⟩
  have hr : 0 ≤ r ∧ r ≤ u := by
    dsimp [r]
    split_ifs
    · exact hp 6
    · exact ⟨le_rfl, hu0⟩
  let f := character c
  have hL0 := branch_nonneg u (p 0) (p 1) l hu (hp 0) (hp 1) hl false
    (f (leafOrder T 0)) (f (leafOrder T 1))
  have hL1 := branch_nonneg u (p 0) (p 1) l hu (hp 0) (hp 1) hl true
    (f (leafOrder T 0)) (f (leafOrder T 1))
  have hR0 := branch_nonneg u (p 2) (p 3) r hu (hp 2) (hp 3) hr false
    (f (leafOrder T 2)) (f (leafOrder T 3))
  have hR1 := branch_nonneg u (p 2) (p 3) r hu (hp 2) (hp 3) hr true
    (f (leafOrder T 2)) (f (leafOrder T 3))
  have hE0 := (trans_bounds u (p 4) hu (hp 4) false (f (leafOrder T 4))).1
  have hE1 := (trans_bounds u (p 4) hu (hp 4) true (f (leafOrder T 4))).1
  change 0 ≤ (trans (p 4) false (f (leafOrder T 4)) *
    (branch (p 0) (p 1) l false (f (leafOrder T 0)) (f (leafOrder T 1)) *
      branch (p 2) (p 3) r false (f (leafOrder T 2)) (f (leafOrder T 3))) +
    trans (p 4) true (f (leafOrder T 4)) *
    (branch (p 0) (p 1) l true (f (leafOrder T 0)) (f (leafOrder T 1)) *
      branch (p 2) (p 3) r true (f (leafOrder T 2)) (f (leafOrder T 3)))) / 2
  positivity

private theorem split_bound (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2)
    (p : EdgeParams) (hp : Admissible u p) (a b : Bool) (hab : a ≠ b) :
    ((1-p 4) * (branch (p 0) (p 1) (p 5) false a a *
                    branch (p 2) (p 3) (p 6) false b b) +
      p 4 * (branch (p 0) (p 1) (p 5) true a a *
                    branch (p 2) (p 3) (p 6) true b b)) / 2 ≤ u/2 := by
  have product_bound (s : Bool) :
      branch (p 0) (p 1) (p 5) s a a * branch (p 2) (p 3) (p 6) s b b ≤ u := by
    have hL0 := branch_nonneg u (p 0) (p 1) (p 5) hu (hp 0) (hp 1) (hp 5) s a a
    have hR0 := branch_nonneg u (p 2) (p 3) (p 6) hu (hp 2) (hp 3) (hp 6) s b b
    have hL1 := branch_le_one u (p 0) (p 1) (p 5) hu (hp 0) (hp 1) (hp 5) s a a
    have hR1 := branch_le_one u (p 2) (p 3) (p 6) hu (hp 2) (hp 3) (hp 6) s b b
    by_cases hsa : s = a
    · have hsb : s ≠ b := by simpa [hsa] using hab
      have hRu := branch_opposite_le u (p 2) (p 3) (p 6) hu (hp 2) (hp 3) (hp 6) s b hsb
      calc
        _ ≤ 1 * branch (p 2) (p 3) (p 6) s b b := mul_le_mul_of_nonneg_right hL1 hR0
        _ ≤ u := by simpa using hRu
    · have hLu := branch_opposite_le u (p 0) (p 1) (p 5) hu (hp 0) (hp 1) (hp 5) s a hsa
      calc
        _ ≤ branch (p 0) (p 1) (p 5) s a a * 1 := mul_le_mul_of_nonneg_left hR1 hL0
        _ ≤ u := by simpa using hLu
  have h := mix_le (p 4) _ _ u (hp 4).1 (by linarith [(hp 4).2])
    (product_bound false) (product_bound true)
  linarith

private theorem cross_bound (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2)
    (p : EdgeParams) (hp : Admissible u p) (a b c d : Bool)
    (hab : a ≠ b) (hcd : c ≠ d) :
    ((1-p 4) * (branch (p 0) (p 1) (p 5) false a b *
                    branch (p 2) (p 3) (p 6) false c d) +
      p 4 * (branch (p 0) (p 1) (p 5) true a b *
                    branch (p 2) (p 3) (p 6) true c d)) / 2 ≤ u^2/2 := by
  have product_bound (s : Bool) :
      branch (p 0) (p 1) (p 5) s a b * branch (p 2) (p 3) (p 6) s c d ≤ u^2 := by
    have hL := branch_discord_le u (p 0) (p 1) (p 5) hu (hp 0) (hp 1) (hp 5) s a b hab
    have hR := branch_discord_le u (p 2) (p 3) (p 6) hu (hp 2) (hp 3) (hp 6) s c d hcd
    have hR0 := branch_nonneg u (p 2) (p 3) (p 6) hu (hp 2) (hp 3) (hp 6) s c d
    calc
      _ ≤ u * branch (p 2) (p 3) (p 6) s c d := mul_le_mul_of_nonneg_right hL hR0
      _ ≤ u*u := mul_le_mul_of_nonneg_left hR hu0
      _ = u^2 := by ring
  have h := mix_le (p 4) _ _ (u^2) (hp 4).1 (by linarith [(hp 4).2])
    (product_bound false) (product_bound true)
  linarith

/-- Exact-model bounds for the four characters used in the alignment. -/
theorem mp_site_bounds (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2)
    (p : EdgeParams) (hp : Admissible u p) :
    siteProbability mpTree p12 p ≤ A u ∧
    siteProbability mpTree p14 p ≤ B u ∧
    siteProbability mpTree p24 p ≤ B u ∧
    siteProbability mpTree p34 p ≤ A u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [siteProbability, mpTree, leafOrder, leftActive, rightActive,
      character, pairLeaves, p12, trans, A] using
      split_bound u hu0 hu p hp true false (by decide)
  · simpa [siteProbability, mpTree, leafOrder, leftActive, rightActive,
      character, pairLeaves, p14, trans, B] using
      cross_bound u hu0 hu p hp true false false true (by decide) (by decide)
  · simpa [siteProbability, mpTree, leafOrder, leftActive, rightActive,
      character, pairLeaves, p24, trans, B] using
      cross_bound u hu0 hu p hp false true false true (by decide) (by decide)
  · simpa [siteProbability, mpTree, leafOrder, leftActive, rightActive,
      character, pairLeaves, p34, trans, A] using
      split_bound u hu0 hu p hp false true (by decide)

/-- No sharing of edge parameters between copies is used in this upper bound. -/
theorem mp_likelihood_upper (N : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2)
    (p : AlignmentParams N) (last : EdgeParams)
    (hp : AdmissibleAlignment u p last) : likelihood mpTree p last ≤ upperValue N u := by
  have hA : 0 ≤ A u := by unfold A; positivity
  have hB : 0 ≤ B u := by unfold B; positivity
  have hblock0 (i : Fin N) : 0 ≤ blockProbability mpTree (p i) := by
    have h0 := siteProbability_nonneg u hu0 hu mpTree p12 (p i 0) (hp.1 i 0)
    have h1 := siteProbability_nonneg u hu0 hu mpTree p14 (p i 1) (hp.1 i 1)
    have h2 := siteProbability_nonneg u hu0 hu mpTree p24 (p i 2) (hp.1 i 2)
    unfold blockProbability
    positivity
  have hblock (i : Fin N) : blockProbability mpTree (p i) ≤ A u * B u * B u := by
    have h0 := (mp_site_bounds u hu0 hu (p i 0) (hp.1 i 0)).1
    have h1 := (mp_site_bounds u hu0 hu (p i 1) (hp.1 i 1)).2.1
    have h2 := (mp_site_bounds u hu0 hu (p i 2) (hp.1 i 2)).2.2.1
    have h10 := siteProbability_nonneg u hu0 hu mpTree p14 (p i 1) (hp.1 i 1)
    have h20 := siteProbability_nonneg u hu0 hu mpTree p24 (p i 2) (hp.1 i 2)
    exact mul_le_mul (mul_le_mul h0 h1 h10 hA) h2 h20 (mul_nonneg hA hB)
  have hprod : (∏ i : Fin N, blockProbability mpTree (p i)) ≤
      (A u * B u * B u)^N := by
    calc
      _ ≤ ∏ _i : Fin N, A u * B u * B u := Finset.prod_le_prod₀
        (fun i _ => hblock0 i) (fun i _ => hblock i)
      _ = _ := by simp
  have hlast := (mp_site_bounds u hu0 hu last hp.2).2.2.2
  have hlast0 := siteProbability_nonneg u hu0 hu mpTree p34 last hp.2
  exact mul_le_mul hprod hlast hlast0 (pow_nonneg (mul_nonneg (mul_nonneg hA hB) hB) N)

end BinaryNCM
