module

public import TaxonSplits.Signs
public import TaxonSplits.Sample

@[expose] public noncomputable section

open TaxonSplits TaxonSplitsProof MeasureTheory ProbabilityTheory
open scoped Classical

namespace TaxonSplits

/-- `thm:approx` The product remainder is monotone in the set of active edges. -/
theorem tree_product_bound {n : ℕ} (tree : Display n) (hv : ValidDisplay tree) (i j : Fin n) :
    |TreeF tree i j - FirstOrder tree i j| ≤
      ((n-2).choose 2 : ℝ)/3 * (2 * defect tree tree.splits) := by
  exact TaxonSplitsProof.tree_product_bound tree hv i j

/-- `thm:approx` A quadratic bound uniform over taxon pairs. -/
theorem tree_expansion {n : ℕ} (hn : 4 ≤ n) (tree : Display n) (hv : ValidDisplay tree) :
    ∀ i j, |TreeF tree i j - FirstOrder tree i j| ≤
      ((n-2).choose 2 : ℝ)/3 * (τ tree)^2 := by
  exact TaxonSplitsProof.tree_expansion hn tree hv

/-- `thm:approx` The mixture error is bounded by the weighted product remainders. -/
theorem mixture_product_bound {n z : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k)) :
    ∀ i j, |MixtureF tree w i j - MixtureLinear tree w i j| ≤ productError tree w := by
  exact TaxonSplitsProof.mixture_product_bound tree w hw ht

/-- `thm:approx` The product estimate implies the squared length estimate. -/
theorem product_le_error {n z : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k)) :
    productError tree w ≤ Error tree w := by
  exact TaxonSplitsProof.product_le_error tree w hw ht

/-- `thm:approx` Average the tree estimate with nonnegative weights. -/
theorem mixture_expansion {n z : ℕ} (hn : 4 ≤ n) (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k)) :
    ∀ i j, |MixtureF tree w i j - MixtureLinear tree w i j| ≤ Error tree w := by
  exact TaxonSplitsProof.mixture_expansion hn tree w hw ht

/-- `thm:approx` The same split weight factor works for all balances. -/
theorem edge_distance_identity {n : ℕ} (s : Split n) (i j : Fin n) (h : i ≠ j) :
    -coefficient s i j = leafOffset s i + leafOffset s j +
      κ n * (if splitType s i j then 0 else 1) := by
  exact TaxonSplitsProof.edge_distance_identity s i j h

/-- `thm:approx` The linear distance is a weighted sum of split semimetrics. -/
theorem represents_linear {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ)
    (hw : ∑ k, w k = 1) :
    Represents (D (MixtureLinear tree w)) (weight tree w) (pendant tree w) := by
  exact TaxonSplitsProof.represents_linear tree w hw

/-- `thm:circular` With positive mixing probabilities every displayed split has positive weight. -/
theorem weight_iff {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ)
    (hw : ∀ k, 0 < w k) (ht : ∀ k, ValidDisplay (tree k)) (s : Split n) :
    0 < weight tree w s ↔ ∃ k, s ∈ (tree k).splits := by
  exact TaxonSplitsProof.weight_iff tree w hw ht s

/-- `thm:circular` A circular split sum has the prescribed isolation indices. -/
theorem circular_index {n : ℕ} (F : Distance n) (w : Split n → ℝ) (u : Fin n → ℝ)
    (hf : Represents F w u) (hw : ∀ t, 0 ≤ w t) (hu : ∀ i, 0 ≤ u i) (h : Circular w)
    (s : Split n) : IsIndex F s (w s) := by
  exact TaxonSplitsProof.circular_index F w u hf hw hu h s

/-- `thm:circular` Signal separation suffices for nonnegative pendant coefficients. -/
theorem pendant_safe {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ)
    (hw : ∀ k, 0 < w k) (h : ∑ k, w k = 1) (ht : ∀ k, ValidDisplay (tree k))
    (hs : ∀ s, 0 < weight tree w s → productError tree w ≤ weight tree w s)
    (i : Fin n) : 0 ≤ pendant tree w i := by
  exact TaxonSplitsProof.pendant_safe tree w hw h ht hs i

/-- `thm:recover` Entrywise perturbations move each isolation index by at most twice the radius. -/
theorem isolation_lipschitz {n : ℕ} (P Q : Distance n) (s : Split n)
    (p q E : ℝ) (hE : 0 ≤ E) (hP : IsIndex P s p) (hQ : IsIndex Q s q)
    (herror : ∀ i j, |P i j - Q i j| ≤ E) :
    |p - q| ≤ 2*E := by
  exact TaxonSplitsProof.isolation_lipschitz P Q s p q E hE hP hQ herror

/-- `thm:recover` The product bound certifies the signs of the split weights. -/
theorem product_support {n z : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k))
    (obs : Distance n) (r c : ℝ) (hr : 0 ≤ r)
    (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hindex : ∀ s, IsIndex (D (MixtureLinear tree w)) s (weight tree w s))
    (hc : 2*(productError tree w+r) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+r)) :
    ∀ s t, IsIndex (D obs) s t → (c < t ↔ 0 < weight tree w s) := by
  exact TaxonSplitsProof.product_support tree w hw ht obs r c hr hobs hindex hc hwmin

/-- `thm:recover` The circular split isolation identity is an input. -/
theorem threshold_support {n z : ℕ} (hn : 4 ≤ n) (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k))
    (obs : Distance n) (r c : ℝ) (hr : 0 ≤ r)
    (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hindex : ∀ s, IsIndex (D (MixtureLinear tree w)) s (weight tree w s))
    (hc : 2*(Error tree w+r) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(Error tree w+r)) :
    ∀ s t, IsIndex (D obs) s t → (c < t ↔ 0 < weight tree w s) := by
  exact TaxonSplitsProof.threshold_support hn tree w hw ht obs r c hr hobs hindex hc hwmin

/-- `thm:recover` The split union follows from circularity and the product error margin. -/
theorem recover_displayed {n z : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 < w k) (h : ∑ k, w k = 1)
    (ht : ∀ k, ValidDisplay (tree k)) (hcirc : Circular (weight tree w))
    (obs : Distance n) (r c : ℝ) (hr : 0 ≤ r)
    (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hc : 2*(productError tree w+r) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+r)) :
    Recovers tree obs c := by
  exact TaxonSplitsProof.recover_displayed tree w hw h ht hcirc obs r c hr hobs hc hwmin

/-- `thm:compress` The proxy recovers the full displayed split system. -/
theorem recover_proxy {n z d : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 < w k) (h : ∑ k, w k = 1)
    (ht : ∀ k, ValidDisplay (tree k)) (hcirc : Circular (weight tree w))
    (obs : Distance n) (hs : ∀ i j, obs i j = obs j i) (hd : ∀ i, obs i i = 0)
    (a : ℝ) (ρ : Fin d → ℝ) (u : Fin d → Fin n → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hap : CenteredApprox obs a ρ u L)
    (r c : ℝ) (hr : 0 ≤ r) (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hc : 2*(productError tree w+(r+L)) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+(r+L))) :
    Recovers tree (proxy a ρ u) c := by
  exact TaxonSplitsProof.recover_proxy tree w hw h ht hcirc obs hs hd a ρ u L hL hap r c hr hobs hc hwmin

/-- `thm:compress` Centered quadratic form control gives a uniform entrywise bound. -/
theorem proxy_error {n d : ℕ} (F : Distance n) (hs : ∀ i j, F i j = F j i)
    (hd : ∀ i, F i i = 0) (a : ℝ) (ρ : Fin d → ℝ) (u : Fin d → Fin n → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (h : CenteredApprox F a ρ u L) (i j : Fin n) :
    |proxy a ρ u i j - F i j| ≤ L := by
  exact TaxonSplitsProof.proxy_error F hs hd a ρ u L hL h i j

/-- `thm:compress` Spectral truncation spends its quadratic form error in the cutoff. -/
theorem spectral_support {n z d : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k))
    (obs : Distance n) (hs : ∀ i j, obs i j = obs j i) (hd : ∀ i, obs i i = 0)
    (a : ℝ) (ρ : Fin d → ℝ) (u : Fin d → Fin n → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (h : CenteredApprox obs a ρ u L)
    (r c : ℝ) (hr : 0 ≤ r) (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hindex : ∀ s, IsIndex (D (MixtureLinear tree w)) s (weight tree w s))
    (hc : 2*(productError tree w+(r+L)) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+(r+L))) :
    ∀ s t, IsIndex (D (proxy a ρ u)) s t → (c < t ↔ 0 < weight tree w s) := by
  exact TaxonSplitsProof.spectral_support tree w hw ht obs hs hd a ρ u L hL h r c hr hobs hindex hc hwmin

/-- `thm:compress` Replacing a band of eigenvalues by a common shift controls the form. -/
theorem truncate_band {n d : ℕ} (F : Distance n) (a : ℝ) (eigen ρ : Fin d → ℝ)
    (u : Fin d → Fin n → ℝ) (L : ℝ)
    (hval : ∀ k, |eigen k - (a + ρ k)| ≤ L)
    (hu : ∀ v : Fin n → ℝ, Centered v → dot v v = ∑ k, (dot v (u k))^2)
    (he : ∀ v : Fin n → ℝ, Centered v →
      dot v (mul F v) = ∑ k, eigen k * (dot v (u k))^2) :
    CenteredApprox F a ρ u L := by
  exact TaxonSplitsProof.truncate_band F a eigen ρ u L hval hu he

/-- `thm:sample` Entrywise error of an average of independent symmetric bounded measurements.
Dependence between entries of the same measurement is allowed. -/
theorem matrix_tail {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 0 < m)
    (X : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (F : Matrix (Fin d) (Fin d) ℝ) (B t : ℝ) (hB : 0 < B) (ht : 0 < t)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = F i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ B)
    (hdiag : ∀ k ω i, X k ω i i = 0) (hs : ∀ k ω i j, X k ω i j = X k ω j i) :
    μ.real {ω | ∃ i j, t ≤ |F i j - (∑ k, X k ω i j) / (m : ℝ)|} ≤
      2 * (d.choose 2 : ℝ) * Real.exp (-2 * (m : ℝ) * (t / B)^2) := by
  exact TaxonSplitsProof.matrix_tail μ hm X hX hi F B t hB ht hmeans hrange hdiag hs

/-- `thm:sample` A single event controls direct decoding and all admissible spectral proxies. -/
theorem sample_recovery {n z m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hn : 4 ≤ n) (hm : 0 < m)
    (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 < w k) (h : ∑ k, w k = 1)
    (ht : ∀ k, ValidDisplay (tree k)) (hcirc : Circular (weight tree w))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin m → Ω → Distance n)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hmn : ∀ k i j, (∫ ω, X k ω i j ∂μ) = MixtureF tree w i j)
    (hb : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((n-2).choose 2 : ℝ))
    (hd : ∀ k ω i, X k ω i i = 0) (hs : ∀ k ω i j, X k ω i j = X k ω j i)
    (r L c : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hc : 2*(productError tree w+(r+L)) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+(r+L))) :
    μ.real {ω |
      let F : Distance n := fun i j => (∑ k, X k ω i j) / (m : ℝ)
      ¬ (Recovers tree F c ∧ ∀ (d : ℕ) (a : ℝ) (ρ : Fin d → ℝ) (u : Fin d → Fin n → ℝ),
        CenteredApprox F a ρ u L → Recovers tree (proxy a ρ u) c)} ≤
      2 * (n.choose 2 : ℝ) * Real.exp (-2 * (m : ℝ) * (r / ((n-2).choose 2 : ℝ))^2) := by
  exact TaxonSplitsProof.sample_recovery hn hm tree w hw h ht hcirc μ X hX hi hmn hb hd hs r L c hr hL hc hwmin

/-- `prop:spectral` The unit split contrast has positive eigenvalue and nonpositive centered complement. -/
theorem split_eigenpair {n : ℕ} (s : Split n) :
    Centered (splitVector s) ∧ dot (splitVector s) (splitVector s) = 1 ∧
    (∀ i, mul (coefficient s) (splitVector s) i = splitEigenvalue s * splitVector s i) ∧
    ∀ v, Centered v → dot v (splitVector s) = 0 → dot v (mul (coefficient s) v) ≤ 0 := by
  exact TaxonSplitsProof.split_eigenpair s

/-- `prop:spectral` Projecting the reference vector onto the observed line certifies its signs. -/
theorem projected_sign {n : ℕ} (s : Split n) (F : Distance n)
    (hF : ∀ i j, F i j = F j i) (θ R : ℝ) (hθ : 0 < θ) (hR : 0 ≤ R)
    (v : Fin n → ℝ) (hv : Leading F v)
    (herror : OperatorError F ((fun i j => base i j) + θ • coefficient s) R)
    (hgap : R < θ * splitEigenvalue s)
    (hmarg : ∀ i, R / (θ*splitEigenvalue s - R) < |splitVector s i|) :
    (∀ i, 0 < v i ↔ i ∈ s.val) ∨ (∀ i, 0 < v i ↔ i ∈ opposite s) := by
  exact TaxonSplitsProof.projected_sign s F hF θ R hθ hR v hv herror hgap hmarg

/-- `prop:spectral` The Euclidean margin suffices for the same sign classification. -/
theorem spectral_sign {n : ℕ} (s : Split n) (F : Distance n)
    (hF : ∀ i j, F i j = F j i) (θ R : ℝ) (hθ : 0 < θ) (hR : 0 ≤ R)
    (v : Fin n → ℝ) (hv : Leading F v)
    (herror : OperatorError F ((fun i j => base i j) + θ • coefficient s) R)
    (hgap : R < θ * splitEigenvalue s)
    (hmarg : ∀ i, Real.sqrt 2 * R / (θ*splitEigenvalue s - R) < |splitVector s i|) :
    (∀ i, 0 < v i ↔ i ∈ s.val) ∨ (∀ i, 0 < v i ↔ i ∈ opposite s) := by
  exact TaxonSplitsProof.spectral_sign s F hF θ R hθ hR v hv herror hgap hmarg

end TaxonSplits
