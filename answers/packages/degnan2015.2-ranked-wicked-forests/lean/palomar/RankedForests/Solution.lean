module

public import RankedForests

@[expose] public section

open scoped BigOperators
open RankedForests
noncomputable section
namespace RankedForestsChallenge

set_option linter.unusedSectionVars false

section

theorem peval_group (p : Poly) (s : Finset (List ℕ)) (x : ℕ → ℝ)
    (hs : ∀ t ∈ p, t.1 ∈ s) :
    peval p x = s.sum (fun m => (coeff p m : ℝ) * monomial m x) := by
  exact RankedForests.peval_group p s x hs

theorem samePoly_sound {p q : Poly} (h : samePoly p q) (x : ℕ → ℝ) :
    peval p x = peval q x := by
  exact RankedForests.samePoly_sound h x

theorem peval_append (p q : Poly) (x : ℕ → ℝ) :
    peval (p ++ q) x = peval p x + peval q x := by
  exact RankedForests.peval_append p q x

theorem peval_scale (c : ℚ) (p : Poly) (x : ℕ → ℝ) :
    peval (pscale c p) x = (c : ℝ) * peval p x := by
  exact RankedForests.peval_scale c p x

theorem peval_difference (p q : Poly) (x : ℕ → ℝ) :
    peval (pdifference p q) x = peval p x - peval q x := by
  exact RankedForests.peval_difference p q x

theorem small_certificates : ∀ n : Fin 5,
    ∀ s ∈ rankings n, ∀ g ∈ rankings n,
      smallCertificate (pdifference (rankedPolynomial n s s) (rankedPolynomial n s g)) := by
  exact RankedForests.small_certificates

theorem certificate_nonneg (p : Poly) (hp : smallCertificate p) (x : ℕ → ℝ)
    (h₀ : 0 ≤ x 0 ∧ x 0 ≤ 1) (h₁ : 0 ≤ x 1 ∧ x 1 ≤ 1) :
    0 ≤ peval p x := by
  exact RankedForests.certificate_nonneg p hp x h₀ h₁

theorem small_dominance (n : ℕ) (hn : n < 5) (s g : Ranking)
    (hs : s ∈ rankings n) (hg : g ∈ rankings n)
    (x : ℕ → ℝ) (hx : ValidParameters n x) :
    probability n s g x ≤ probability n s s x := by
  exact RankedForests.small_dominance n hn s g hs hg x hx

theorem five_polynomials :
    samePoly (rankedPolynomial 5 leftTree leftTree) selfPoly ∧
    samePoly (rankedPolynomial 5 leftTree rightTree) crossPoly ∧
    samePoly (rankedPolynomial 5 rightTree rightTree) selfPoly ∧
    samePoly (rankedPolynomial 5 rightTree leftTree) crossPoly := by
  exact RankedForests.five_polynomials

theorem pair_region (x y : ℕ → ℝ)
    (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 leftTree rightTree x y ↔ 0 < margin x ∧ 0 < margin y := by
  exact RankedForests.pair_region x y hx hy

theorem witness_parameters : ValidParameters 5 witnessParameters := by
  exact RankedForests.witness_parameters

theorem witness_values :
    probability 5 leftTree leftTree witnessParameters =
      468682306229 / 50000000000000 ∧
    probability 5 leftTree rightTree witnessParameters =
      941691802563 / 100000000000000 ∧
    probability 5 rightTree rightTree witnessParameters =
      468682306229 / 50000000000000 ∧
    probability 5 rightTree leftTree witnessParameters =
      941691802563 / 100000000000000 := by
  exact RankedForests.witness_values

theorem five_wicked : WickedPair 5 leftTree rightTree
    witnessParameters witnessParameters := by
  exact RankedForests.five_wicked

theorem minimum_taxa :
    IsLeast {n : ℕ | ∃ s t x y, WickedPair n s t x y} 5 := by
  exact RankedForests.minimum_taxa

theorem exchange_below :
    ∀ i : Fin 4, ∀ a b : Fin 32, below (exchange i a) (exchange i b) = below a b := by
  exact RankedForests.exchange_below

theorem masks_bounded : ∀ s ∈ rankings 5, (∀ m ∈ s, m < 32) ∧
    ∀ j : Fin 5, ∀ m ∈ lineages 5 s j, m < 32 := by
  exact RankedForests.masks_bounded

theorem swap_rankings : ∀ i : Fin 4, ∀ s ∈ rankings 5,
    swapLabels i s ∈ rankings 5 ∧ swapLabels i (swapLabels i s) = s := by
  exact RankedForests.swap_rankings

theorem lineage_permutation : ∀ i : Fin 4, ∀ s ∈ rankings 5, ∀ j : Fin 5,
    (lineages 5 (swapLabels i s) j).Perm ((lineages 5 s j).map (exchange i)) := by
  exact RankedForests.lineage_permutation

theorem exchange_state (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j : ℕ) (he : e < 3) (hj : j < 5) :
    stateOK 5 (swapLabels i s) (swapLabels i g) e j = stateOK 5 s g e j := by
  exact RankedForests.exchange_state i s g hs hg e j he hj

theorem exchange_allowed (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j : ℕ) (he : e < 3) (hj : j < 5) :
    allowed 5 (swapLabels i s) (swapLabels i g) e j = allowed 5 s g e j := by
  exact RankedForests.exchange_allowed i s g hs hg e j he hj

theorem exchange_rate (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j : ℕ) (he : e < 3) (hj : j < 5) :
    rate 5 (swapLabels i s) (swapLabels i g) e j = rate 5 s g e j := by
  exact RankedForests.exchange_rate i s g hs hg e j he hj

theorem exchange_transfer (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j k : ℕ)
    (he : e < 3) (hj : j ≤ k) (hk : k < 5) :
    transfer 5 (swapLabels i s) (swapLabels i g) e j k = transfer 5 s g e j k := by
  exact RankedForests.exchange_transfer i s g hs hg e j k he hj hk

theorem exchange_polynomial (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) :
    rankedPolynomial 5 (swapLabels i s) (swapLabels i g) = rankedPolynomial 5 s g := by
  exact RankedForests.exchange_polynomial i s g hs hg

theorem swap_injective (i : Fin 4) (s t : Ranking)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5) (h : swapLabels i s = swapLabels i t) :
    s = t := by
  exact RankedForests.swap_injective i s t hs ht h

theorem relabel_mem (w : List (Fin 4)) (s : Ranking) (hs : s ∈ rankings 5) :
    relabel w s ∈ rankings 5 := by
  exact RankedForests.relabel_mem w s hs

theorem relabel_injective (w : List (Fin 4)) (s t : Ranking)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5) (h : relabel w s = relabel w t) :
    s = t := by
  exact RankedForests.relabel_injective w s t hs ht h

theorem relabel_polynomial (w : List (Fin 4)) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) :
    rankedPolynomial 5 (relabel w s) (relabel w g) = rankedPolynomial 5 s g := by
  exact RankedForests.relabel_polynomial w s g hs hg

theorem relabel_wicked (w : List (Fin 4)) (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5) :
    WickedPair 5 (relabel w s) (relabel w t) x y ↔ WickedPair 5 s t x y := by
  exact RankedForests.relabel_wicked w s t x y hs ht

theorem normalize_rank (s : Ranking) (hs : s ∈ rankings 5) :
    ∃ w : List (Fin 4), relabel w s ∈ canonical := by
  exact RankedForests.normalize_rank s hs

theorem canonical_pair (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ canonical) (h : WickedPair 5 s t x y) : s = leftTree ∧ t = rightTree := by
  exact RankedForests.canonical_pair s t x y hs h

theorem canonical_iff (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ canonical) (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 s t x y ↔ s = leftTree ∧ t = rightTree ∧ 0 < margin x ∧ 0 < margin y := by
  exact RankedForests.canonical_iff s t x y hs hx hy

theorem partner_unique (s t u : Ranking) (x y z : ℕ → ℝ)
    (hs : s ∈ canonical) (ht : WickedPair 5 s t x y) (hu : WickedPair 5 s u x z) :
    t = u := by
  exact RankedForests.partner_unique s t u x y z hs ht hu

theorem five_pair_criterion (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5)
    (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 s t x y ↔ equivalent s t ∧ 0 < margin x ∧ 0 < margin y := by
  exact RankedForests.five_pair_criterion s t x y hs ht hx hy

theorem unique_partner (s t u : Ranking) (x y z : ℕ → ℝ)
    (ht : WickedPair 5 s t x y) (hu : WickedPair 5 s u x z) : t = u := by
  exact RankedForests.unique_partner s t u x y z ht hu

theorem forest_bound (W : Finset Ranking) (x : Ranking → ℕ → ℝ)
    (hw : ∀ s ∈ W, ∀ t ∈ W, s ≠ t → WickedPair 5 s t (x s) (x t)) :
    W.card ≤ 2 := by
  exact RankedForests.forest_bound W x hw

theorem forest_attains :
    ∃ W : Finset Ranking, W.card = 2 ∧ ∀ s ∈ W, ∀ t ∈ W, s ≠ t →
      WickedPair 5 s t witnessParameters witnessParameters := by
  exact RankedForests.forest_attains

theorem collapsed_margin (z : ℝ) :
    margin (fun e => if e = 2 then z else 1) =
      (z-1)^2 * (2*z^2 + 2*z - 3) / 36 := by
  exact RankedForests.collapsed_margin z

theorem linear_margin (x : ℕ → ℝ) :
    180 * margin x = x 0 * slope (x 1) (x 2) - thresholdNumerator (x 1) (x 2) := by
  exact RankedForests.linear_margin x

theorem slope_bounds (y z : ℝ) (hy : 0 < y) (hy' : y < 1)
    (hz : 0 < z) (hz' : z < 1) :
    0 < slope y z ∧ slope y z ≤ 90 := by
  exact RankedForests.slope_bounds y z hy hy' hz hz'

theorem earliest_interval (x : ℕ → ℝ) (hx : ValidParameters 5 x) :
    0 < margin x ↔ thresholdNumerator (x 1) (x 2) / slope (x 1) (x 2) < x 0 := by
  exact RankedForests.earliest_interval x hx

theorem boundary_loss (x : ℕ → ℝ) :
    180 * (boundary (x 2) - margin x) =
      (1 - x 0) * slope (x 1) (x 2) + (1 - x 1) *
       ((1 + x 1) * curvature (x 2) - 50*(x 2)^2 - 10*(x 2)^3 - 60*(x 2) + 120) := by
  exact RankedForests.boundary_loss x

theorem terminal_necessary (x : ℕ → ℝ) (hx : ValidParameters 5 x) (h : 0 < margin x) :
    0 < 2*(x 2)^2 + 2*x 2 - 3 := by
  exact RankedForests.terminal_necessary x hx h

theorem terminal_sufficient (z : ℝ) (hz : 0 < z) (hz' : z < 1)
    (h : 0 < 2*z^2 + 2*z - 3) :
    ∃ x : ℕ → ℝ, ValidParameters 5 x ∧ x 2 = z ∧ 0 < margin x := by
  exact RankedForests.terminal_sufficient z hz hz' h

theorem terminal_projection (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    (∃ x, ValidParameters 5 x ∧ x 2 = z ∧ WickedPair 5 leftTree rightTree x x) ↔
       0 < 2*z^2 + 2*z - 3 := by
  exact RankedForests.terminal_projection z hz hz'

end

end RankedForestsChallenge
