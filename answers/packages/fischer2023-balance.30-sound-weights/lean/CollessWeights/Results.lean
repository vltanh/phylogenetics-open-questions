module

public import CollessWeights.Prime
public import CollessWeights.Tower
public import CollessWeights.Trees

@[expose] public section
namespace CollessWeights
open scoped BigOperators

theorem regular_code_valuation (w : List ℕ) (hw : allowed w) (k : ℕ) (hk : 2 ≤ k) :
    (code (regular w)).factorization (primeAt k) = profile k w := by
  induction w with
  | nil => simp [regular, code, profile]
  | cons d w ih =>
      have hd := allowed_head_ge_two hw
      have ht := allowed_tail hw
      have hne : code (regular w) ≠ 0 := by
        have h := (code_bound _ (regular_valid ht)).1
        omega
      have he : (primeAt d).factorization (primeAt k) = if k = d then 1 else 0 := by
        by_cases he : k = d
        · subst k
          simp [(primeAt_prime d).factorization_self]
        · have hp : primeAt k ≠ primeAt d := by
            intro h
            have hn := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
              (show Nat.nth Nat.Prime (k-1) = Nat.nth Nat.Prime (d-1) from h)
            omega
          simp [(primeAt_prime d).factorization, hp, he]
      simp only [regular, code, if_pos hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Nat.factorization_mul (primeAt_prime d).ne_zero (pow_ne_zero _ hne),
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, ih ht, he]
      rfl

theorem prime_sound (D : Dissimilarity) (hD : Faithful D) : Sound D primeWeight := by
  apply (hyperplane_criterion D hD primeWeight prime_weight_nonneg).2
  intro u v hu hv hne he
  have hsize : fsize primeWeight (regular u) = fsize primeWeight (regular v) := by
    simpa only [adjusted_size primeWeight u hu, adjusted_size primeWeight v hv] using he
  have hcasts := congrArg Real.exp hsize
  rw [code_is_size _ (regular_valid hu), code_is_size _ (regular_valid hv)] at hcasts
  have hcode : code (regular u) = code (regular v) := by exact_mod_cast hcasts
  apply hne
  apply recover_profile _ _ hu hv
  intro k hk
  rw [← regular_code_valuation u hu k hk, ← regular_code_valuation v hv k hk, hcode]

theorem prime_comb_from_growth (D : Dissimilarity)
    (comb_max : ∀ f, (∀ k, 0 ≤ f k) → CombGrowth f → UniqueCombMax D f) :
    UniqueCombMax D primeWeight :=
  comb_max primeWeight prime_weight_nonneg prime_growth

theorem tower_comb_from_growth (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity)
    (comb_max : ∀ f, (∀ k, 0 ≤ f k) → CombGrowth f → UniqueCombMax D f) :
    UniqueCombMax D (tower p m) := by
  apply comb_max _ (fun k => le_trans (by norm_num) (tower_bounds p m k hp hm).1.le)
  exact tower_growth p m hp hm

theorem colliding_words_unsound (D : Dissimilarity) (hD : Faithful D)
    (f : ℕ → ℝ) (hpos : ∀ k, 0 ≤ f k) (u v : List ℕ) (hu : allowed u) (hv : allowed v)
    (hne : u ≠ v) (he : fsize f (regular u) = fsize f (regular v)) : ¬ Sound D f := by
  intro sound
  apply ((hyperplane_criterion D hD f hpos).mp sound) u v hu hv hne
  simpa only [adjusted_size f u hu, adjusted_size f v hv] using he

end CollessWeights
