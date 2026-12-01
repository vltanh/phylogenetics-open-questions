import CanonicalIndependence.Fourier

noncomputable section
namespace CanonicalIndependence

open MvPolynomial
open scoped BigOperators

lemma walsh_signs (d : ℕ) (r s : Word d) : walsh d r s = 1 ∨ walsh d r s = -1 := by
  unfold walsh
  suffices ∀ t : Finset (Fin d),
      (∏ k ∈ t, if r k && s k then (-1 : ℤ) else 1) = 1 ∨
      (∏ k ∈ t, if r k && s k then (-1 : ℤ) else 1) = -1 from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
      rw [Finset.prod_insert hat]
      rcases ih with h | h <;> rw [h] <;> cases r a <;> cases s a <;> norm_num

@[simp] lemma walsh_zero_left (d : ℕ) (s : Word d) : walsh d (zeroWord d) s = 1 := by
  simp [walsh, zeroWord]

@[simp] lemma walsh_zero_right (d : ℕ) (r : Word d) : walsh d r (zeroWord d) = 1 := by
  simp [walsh, zeroWord]

/-- Walsh orthogonality is proved for every dimension by factoring the character sum. -/
theorem walsh_orthogonal (d : ℕ) (r t : Word d) :
    ∑ s : Word d, walsh d r s * walsh d t s =
      if r = t then (2 : ℤ) ^ d else 0 := by
  classical
  let f : Fin d → Bool → ℤ := fun k b =>
    (if r k && b then -1 else 1) * (if t k && b then -1 else 1)
  have hfactor : ∑ s : Word d, walsh d r s * walsh d t s =
      ∏ k : Fin d, ∑ b : Bool, f k b := by
    simp only [walsh, ← Finset.prod_mul_distrib]
    simpa only [Fintype.piFinset_univ, f] using
      (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) f)
  have hbit (k : Fin d) : ∑ b : Bool, f k b = if r k = t k then 2 else 0 := by
    cases hr : r k <;> cases ht : t k <;> norm_num [f, hr, ht, Fintype.sum_bool]
  rw [hfactor]
  simp only [hbit]
  by_cases h : r = t
  · simp [h]
  · have he : ∃ k, r k ≠ t k := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨k, hk⟩ := he
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

@[simp] theorem walsh_order (d : ℕ) :
    Fintype.card (Option (NonzeroWord d)) = 2 ^ d := by
  rw [Fintype.card_congr (wordEquiv d)]
  simp [Word]

/-- The certificate is constructed, not assumed, for the actual character matrix. -/
def walshHadamard (d : ℕ) : NormalizedHadamard (NonzeroWord d) where
  entry := walshEntry d
  signs := fun i j => walsh_signs d _ _
  first_row := by intro j; simp [walshEntry, wordEquiv]
  first_col := by intro i; simp [walshEntry, wordEquiv]
  orthogonal := by
    intro i j
    have h := walsh_orthogonal d (wordEquiv d i) (wordEquiv d j)
    have hs : (∑ k : Option (NonzeroWord d), walshEntry d i k * walshEntry d j k) =
        ∑ k : Word d, walsh d (wordEquiv d i) k * walsh d (wordEquiv d j) k := by
      exact (wordEquiv d).sum_comp (fun k : Word d =>
        walsh d (wordEquiv d i) k * walsh d (wordEquiv d j) k)
    rw [hs, h, walsh_order]
    simp

lemma walsh_order_ne_two (d : ℕ) (hd : 2 ≤ d) :
    Fintype.card (Option (NonzeroWord d)) ≠ 2 := by
  rw [walsh_order]
  have h4 : 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd
  omega

private theorem walshCanonical_eq (K : Type*) [CommRing K] (d : ℕ) :
    walshCanonical K d = canonical K (walshHadamard d) := by
  funext i
  cases i <;> rfl

private theorem walshPatternCoordinates_eq (K : Type*) [CommRing K] (d : ℕ) :
    walshPatternCoordinates K d = inPatternCoordinates K (walshHadamard d) := by
  funext i
  rw [walshPatternCoordinates, walshCanonical_eq]
  rfl

/-- Independence holds for the whole canonical family. -/
theorem walsh_canonical_independent (K : Type*) [CommRing K] [Nontrivial K]
    (d : ℕ) (hd : 2 ≤ d) : AlgebraicIndependent K (walshCanonical K d) := by
  rw [walshCanonical_eq]
  exact canonical_independent (walshHadamard d) (walsh_order_ne_two d hd)

/-- The original conjecture in site-pattern variables, with the exact characteristic restriction. -/
theorem walsh_pattern_independent (K : Type*) [Field K]
    (d : ℕ) (hd : 2 ≤ d) (h2 : (2 : K) ≠ 0) :
    AlgebraicIndependent K (walshPatternCoordinates K d) := by
  rw [walshPatternCoordinates_eq]
  apply pattern_coordinates_independent (walshHadamard d) K (walsh_order_ne_two d hd)
  simpa only [walsh_order, Nat.cast_pow, Nat.cast_ofNat] using pow_ne_zero d h2

/-- Choosing the indices associated with an arbitrary phylogenetic tree preserves independence. -/
theorem walsh_pattern_subfamily_independent (K : Type*) [Field K]
    (d : ℕ) (hd : 2 ≤ d) (h2 : (2 : K) ≠ 0)
    (S : Set (Option (NonzeroWord d))) :
    AlgebraicIndependent K (fun i : S => walshPatternCoordinates K d i.val) :=
  (walsh_pattern_independent K d hd h2).comp Subtype.val Subtype.val_injective

theorem walsh_pattern_char_two (K : Type*) [CommRing K] [CharP K 2]
    (d : ℕ) (i : NonzeroWord d) : walshPatternCoordinates K d (some i) = 0 := by
  rw [walshPatternCoordinates_eq]
  exact pattern_binomial_char_two (walshHadamard d) K i

end CanonicalIndependence
