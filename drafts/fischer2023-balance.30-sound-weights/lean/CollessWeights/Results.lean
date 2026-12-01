module

public import CollessWeights.Defs

public section
namespace CollessWeights

theorem profile_nil (k : ℕ) : profile k [] = 0 := by rfl

theorem profile_cons (k d : ℕ) (w : List ℕ) :
    profile k (d::w) = (if k = d then 1 else 0) + d * profile k w := by rfl

/-- Lemma 1. Internal counts determine the fully symmetric degree word. -/
theorem recover_profile (u v : List ℕ) (hu : allowed u) (hv : allowed v)
    (eqP : ∀ k, 2 ≤ k → profile k u = profile k v) : u = v := by
  sorry

/-- Degree conservation removes the leaf coordinate. -/
theorem adjusted_size (f : ℕ → ℝ) (w : List ℕ) (hw : allowed w) :
    fsize f (regular w) = profileSize f w := by
  sorry

theorem hyperplane_criterion (D : Dissimilarity) (hD : Faithful D) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) : Sound D f ↔ ∀ u v, allowed u → allowed v →
      u ≠ v → profileSize f u ≠ profileSize f v := by
  sorry

/-- The prime product for arbitrary trees. -/
theorem code_is_size (T : Tree) (hT : Valid T) :
    Real.exp (fsize primeWeight T) = (code T : ℝ) := by
  sorry

theorem code_bound (T : Tree) (hT : Valid T) :
    1 ≤ code T ∧ code T ≤ 2^(2*(leaves T - 1)) := by
  sorry

theorem prime_gap (n : ℕ) (T U : Tree) (hT : Valid T) (hU : Valid U)
    (bt : leaves T ≤ n) (bu : leaves U ≤ n)
    (different : fsize primeWeight T ≠ fsize primeWeight U) :
    (1:ℝ)/2^(2*(n-1)) ≤ |fsize primeWeight T - fsize primeWeight U| := by
  sorry

theorem prime_sound (D : Dissimilarity) (hD : Faithful D) : Sound D primeWeight := by
  sorry

theorem tower_sound (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity) (hD : Faithful D) : Sound D (tower p m) := by
  sorry

theorem tower_power (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    (tower p m d)^(m^d) = (p : ℝ) := by
  sorry

theorem tower_bounds (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    1 < tower p m d ∧ tower p m d ≤ (p : ℝ) := by
  sorry

theorem prime_growth : CombGrowth primeWeight := by
  sorry

theorem tower_growth (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    CombGrowth (tower p m) := by
  sorry

/-- Mir, Rotger and Rosselló, Theorem 18 (cited result). -/
theorem mir_theorem18 (D : Dissimilarity) (hD : standard D) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hg : CombGrowth f) : UniqueCombMax D f := by
  sorry

theorem prime_comb (D : Dissimilarity) (hD : standard D) : UniqueCombMax D primeWeight := by
  apply mir_theorem18 D hD primeWeight _ prime_growth
  intro k
  unfold primeWeight
  split_ifs with hk
  · apply Real.log_nonneg
    change 1 ≤ ((Nat.nth Nat.Prime (k-1) : ℕ) : ℝ)
    exact_mod_cast (Nat.prime_nth_prime (k-1)).one_le
  · exact le_rfl

theorem tower_comb (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity) (hD : standard D) : UniqueCombMax D (tower p m) := by
  apply mir_theorem18 D hD (tower p m) _ (tower_growth p m hp hm)
  intro k
  linarith [(tower_bounds p m k hp hm).1]

/-- Equal-leaf, equal-size unequal words over the specified internal alphabet. -/
theorem reciprocal_collision (A : Finset ℕ) (ha : ∀ a ∈ A, 2 ≤ a)
    (hs : 1 < ∑ a ∈ A, (1:ℚ)/a) (f : ℕ → ℝ) (hf : commensurateOn f A) :
    ∃ u v : List ℕ, (∀ a ∈ u, a ∈ A) ∧ (∀ a ∈ v, a ∈ A) ∧
      u ≠ v ∧ u.prod = v.prod ∧ fsize f (regular u) = fsize f (regular v) := by
  sorry

theorem reciprocal_unsound (D : Dissimilarity) (hD : Faithful D)
    (A : Finset ℕ) (ha : ∀ a ∈ A, 2 ≤ a) (hs : 1 < ∑ a ∈ A, (1:ℚ)/a)
    (f : ℕ → ℝ) (hpos : ∀ k, 0 ≤ f k) (hf : commensurateOn f A) : ¬ Sound D f := by
  obtain ⟨u,v,hu,hv,ne,_,eq⟩ := reciprocal_collision A ha hs f hf
  have gu : allowed u := fun a h => ha a (hu a h)
  have gv : allowed v := fun a h => ha a (hv a h)
  intro sound
  apply ((hyperplane_criterion D hD f hpos).mp sound) u v gu gv ne
  simpa [adjusted_size f u gu, adjusted_size f v gv] using eq

theorem radical_unsound (r : ℝ) (hr : 0 < r) (t : ℕ) (ht : 1 ≤ t)
    (hq : ∃ q : ℚ, r^t = (q : ℝ)) (D : Dissimilarity) (hD : Faithful D) :
    ¬ Sound D (fun k => r^k) := by
  sorry

end CollessWeights
