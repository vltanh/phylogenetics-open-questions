module

public import ContinuousLikelihood.Edge
public import ContinuousLikelihood.Polynomial

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- The true subtree weights and the competitor factorizations suffice for split recovery.  Paper `ext:consensus`. -/
theorem protected_edges {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (v l u U : ℝ) (h : ℕ) (hn : n < 2 ^ (h + 1))
    (hp : ProbabilityLaw p) (hv : 0 < v) (hl : 0 < l) (hl1 : l ≤ 1)
    (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ ∃ w z, Clade p v l A w ∧ Clade p v l Aᶜ z ∧
      ∀ a ∈ A, ∀ b ∈ Aᶜ, mag p a b ≤ u * (w a * z b))
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t x, stochastic x → quartetLaw (T t) (output (d t) x))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ x, stochastic x ∧ q = output (d t) x)
    (htrue : p ∈ L t₀) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log (Fintype.card ι) ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * gap (v * l ^ (h + 1)) u ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget (Fintype.card ι) j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    independentMass p (failure L T t₀ R W k) ≤ 2 / k := by
  have armsAtEdge : ∀ A ∈ R, internal A ∧ shortPairs p (v * l ^ (h + 1)) u A := by
    intro A a
    obtain ⟨hi, w, z, hleft, hright, across⟩ := hR A a
    exact ⟨hi, edge_links p v l u A w z hleft hright hv hl hl1 hu h hn across⟩
  exact polynomial_consensus p d T L t₀ R _ u U hp (by positivity) hu hu1
    armsAtEdge hT hQ hfit htrue hk h1 haU hd hδ hkU

end ContinuousLikelihood
