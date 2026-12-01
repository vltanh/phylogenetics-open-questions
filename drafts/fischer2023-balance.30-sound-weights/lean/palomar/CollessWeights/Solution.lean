module
public import CollessWeights.Results
public section
namespace CollessWeightsChallenge
open CollessWeights

/-- Lemma 1, empty-word counts. -/
theorem profile_nil (k : ℕ) : profile k [] = 0 := by
  exact CollessWeights.profile_nil k

/-- Lemma 1, prefix degree counts. -/
theorem profile_cons (k d : ℕ) (w : List ℕ) :
    profile k (d::w) = (if k = d then 1 else 0) + d * profile k w := by
  exact CollessWeights.profile_cons k d w

/-- Lemma 1, decoding the internal profile. -/
theorem recover_profile (u v : List ℕ) (hu : allowed u) (hv : allowed v)
    (eqP : ∀ k, 2 ≤ k → profile k u = profile k v) : u = v := by
  exact CollessWeights.recover_profile u v hu hv eqP

/-- Section 2, affine leaf-coordinate elimination. -/
theorem adjusted_size (f : ℕ → ℝ) (w : List ℕ) (hw : allowed w) :
    fsize f (regular w) = profileSize f w := by
  exact CollessWeights.adjusted_size f w hw

/-- Section 2, exact exceptional hyperplanes. -/
theorem hyperplane_criterion (D : Dissimilarity) (hD : Faithful D) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) : Sound D f ↔ ∀ u v, allowed u → allowed v →
      u ≠ v → profileSize f u ≠ profileSize f v := by
  exact CollessWeights.hyperplane_criterion D hD f hf

/-- Theorem 2, prime product encodes log-size. -/
theorem code_is_size (T : Tree) (hT : Valid T) :
    Real.exp (fsize primeWeight T) = (code T : ℝ) := by
  exact CollessWeights.code_is_size T hT

/-- Theorem 2, linear-bit bound. -/
theorem code_bound (T : Tree) (hT : Valid T) :
    1 ≤ code T ∧ code T ≤ 2^(2*(leaves T - 1)) := by
  exact CollessWeights.code_bound T hT

/-- Theorem 2, size separation. -/
theorem prime_gap (n : ℕ) (T U : Tree) (hT : Valid T) (hU : Valid U)
    (bt : leaves T ≤ n) (bu : leaves U ≤ n)
    (different : fsize primeWeight T ≠ fsize primeWeight U) :
    (1:ℝ)/2^(2*(n-1)) ≤ |fsize primeWeight T - fsize primeWeight U| := by
  exact CollessWeights.prime_gap n T U hT hU bt bu different

/-- Theorem 2, prime-log soundness. -/
theorem prime_sound (D : Dissimilarity) (hD : Faithful D) : Sound D primeWeight := by
  exact CollessWeights.prime_sound D hD

/-- Theorem 3, bounded algebraic soundness. -/
theorem tower_sound (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity) (hD : Faithful D) : Sound D (tower p m) := by
  exact CollessWeights.tower_sound p m hp hm D hD

/-- Theorem 3, explicit algebraic equation. -/
theorem tower_power (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    (tower p m d)^(m^d) = (p : ℝ) := by
  exact CollessWeights.tower_power p m d hp hm

/-- Theorem 3, uniform boundedness. -/
theorem tower_bounds (p m d : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    1 < tower p m d ∧ tower p m d ≤ (p : ℝ) := by
  exact CollessWeights.tower_bounds p m d hp hm

/-- Corollary 4, prime-log growth. -/
theorem prime_growth : CombGrowth primeWeight := by
  exact CollessWeights.prime_growth

/-- Corollary 4, radical growth. -/
theorem tower_growth (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m) :
    CombGrowth (tower p m) := by
  exact CollessWeights.tower_growth p m hp hm

/-- Mir, Rotger and Rosselló Theorem 18, unique maximizing comb. -/
theorem mir_theorem18 (D : Dissimilarity) (hD : standard D) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hg : CombGrowth f) : UniqueCombMax D f := by
  exact CollessWeights.mir_theorem18 D hD f hf hg

/-- Corollary 4, prime-log comb maximum. -/
theorem prime_comb (D : Dissimilarity) (hD : standard D) : UniqueCombMax D primeWeight := by
  exact CollessWeights.prime_comb D hD

/-- Corollary 4, bounded algebraic comb maximum. -/
theorem tower_comb (p m : ℕ) (hp : Nat.Prime p) (hm : 2 ≤ m)
    (D : Dissimilarity) (hD : standard D) : UniqueCombMax D (tower p m) := by
  exact CollessWeights.tower_comb p m hp hm D hD

/-- Theorem 5, a collision with equal leaf counts and degrees in the given alphabet. -/
theorem reciprocal_collision (A : Finset ℕ) (ha : ∀ a ∈ A, 2 ≤ a)
    (hs : 1 < ∑ a ∈ A, (1:ℚ)/a) (f : ℕ → ℝ) (hf : commensurateOn f A) :
    ∃ u v : List ℕ, (∀ a ∈ u, a ∈ A) ∧ (∀ a ∈ v, a ∈ A) ∧
      u ≠ v ∧ u.prod = v.prod ∧ fsize f (regular u) = fsize f (regular v) := by
  exact CollessWeights.reciprocal_collision A ha hs f hf

/-- Theorem 5, zero-index obstruction. -/
theorem reciprocal_unsound (D : Dissimilarity) (hD : Faithful D)
    (A : Finset ℕ) (ha : ∀ a ∈ A, 2 ≤ a) (hs : 1 < ∑ a ∈ A, (1:ℚ)/a)
    (f : ℕ → ℝ) (hpos : ∀ k, 0 ≤ f k) (hf : commensurateOn f A) : ¬ Sound D f := by
  exact CollessWeights.reciprocal_unsound D hD A ha hs f hpos hf

/-- Corollary 6, positive bases having a rational power. -/
theorem radical_unsound (r : ℝ) (hr : 0 < r) (t : ℕ) (ht : 1 ≤ t)
    (hq : ∃ q : ℚ, r^t = (q : ℝ)) (D : Dissimilarity) (hD : Faithful D) :
    ¬ Sound D (fun k => r^k) := by
  exact CollessWeights.radical_unsound r hr t ht hq D hD

end CollessWeightsChallenge
