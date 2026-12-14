module
public import ShortTBR.Results

@[expose] public noncomputable section

namespace ShortTBRChallenge
open ShortTBR Finset
open scoped Classical

theorem pointwise_change (a b : Both) :
    change a b = -1 ∨ change a b = 0 ∨ change a b = 1 :=
  ShortTBR.pointwise_change a b

theorem short_edges (c : Cut) (u P : ℝ)
    (hu : 0 < u) (scale : 96*P^2 ≤ u) (v : c.valid u P) (m : ℕ) :
    c.parity/2 ≤ E (scores c) id ∧ u/2 ≤ E (scores c) id ∧
    risk c m ≤ Real.exp (-(m : ℝ)*(c.parity/8)) ∧
    risk c m ≤ Real.exp (-(m : ℝ)*(u/8)) :=
  ShortTBR.short_edges c u P hu scale v m

theorem equal_graph (n m : ℕ) (hn : 4 ≤ n) (g : Edges) (p : ℝ) (hp : 0 < p)
    (hs : p ≤ 1/96) (v : Neighborhood (siteMass (n := n) p g) g p p) :
    (∀ h, TBR n g h → (∀ t : Pattern n, |difference g h t| ≤ 1) ∧ p/2 ≤ meanGap n p g h) ∧
    lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(p/8)) :=
  ShortTBR.equal_graph n m hn g p hp hs v

theorem unequal_graph (n m : ℕ) (g : Edges) (f : (ℕ × ℕ) → ℝ)
    (u P : ℝ) (hu : 0 < u) (hp : u ≤ P) (scale : 96*P^2 ≤ u)
    (hr : ∀ e ∈ g, u ≤ f e ∧ f e ≤ P)
    (v : Neighborhood (weightedSiteMass (n := n) f g) g u P) :
    (∀ h, TBR n g h → u/2 ≤ weightedMeanGap n f g h) ∧
    weightedLossRisk n m f g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(u/8)) :=
  ShortTBR.unequal_graph n m g f u P hu hp scale hr v

theorem path_identity (p : ℝ) (hp : p < 1/2) (c : Cut) (v : c.valid p p) :
    2*E (scores c) id =
    cost (1-2*p) (traceOf c.left).final (traceOf c.right).final -
    cost (1-2*p) (traceOf c.left).old (traceOf c.right).old :=
  ShortTBR.path_identity p hp c v

theorem word_min (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (r : Route)
    (v : r.valid p p) (m : r.branching) (f : Trace → ℝ) (hf : BlendTrace f) :
    ∃ t, Word y r.dist t ∧ f t ≤ f (traceOf r) :=
  ShortTBR.word_min y p hy he r v m f hf

theorem strict_gap (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y)
    (test : Tests y) (c : Cut) (v : c.valid p p) : 0 < E (scores c) id :=
  ShortTBR.strict_gap y p hy he ok test c v

theorem strict_graph (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y)
    (test : Tests y) (n : ℕ) (g h : Edges) (k : TBR n g h)
    (v : Neighborhood (siteMass (n := n) p g) g p p) : 0 < meanGap n p g h :=
  ShortTBR.strict_graph y p hy he ok test n g h k v

theorem witness_gap {p : ℝ} (_hp : 0 < p) (hp' : p < 1/2) (n : ℕ) :
    E (scores (witness p n)) id = (1-2*p)/4 *
      (2*sn p n*dn p n - (dn p n)^2 - ((1-2*p)*sn p n)^2) :=
  ShortTBR.witness_gap _hp hp' n

theorem transition (cert : ∀ y : ℝ, 5/9 ≤ y → Tests y) :
    ∃ p₀ : ℝ, 116412549225/10^12 < p₀ ∧ p₀ < 116412549226/10^12 ∧
    (∀ p : ℝ, 0 < p → p ≤ p₀ → ∀ c : Cut, c.valid p p → 0 < E (scores c) id) ∧
    (∀ p : ℝ, p₀ < p → p < 1/2 → ∃ n, E (scores (witness p n)) id < 0) :=
  ShortTBR.transition cert

theorem site_tail (p μ : ℝ) (hp : 0 < p) (h : p < 1/2)
    (l : 0 < μ) (u : μ < 1) (c : Cut) (v : c.valid p p) (g : μ ≤ E (scores c) id) (m : ℕ) :
    risk c m ≤ Real.exp (-(m : ℝ)*(μ^2/2)) :=
  ShortTBR.site_tail p μ hp h l u c v g m

theorem graph_tail (p μ : ℝ) (hp : 0 < p) (h : p < 1/2)
    (l : 0 < μ) (u : μ < 1) (gaps : ∀ c : Cut, c.valid p p → μ ≤ E (scores c) id)
    (n m : ℕ) (hn : 4 ≤ n) (g : Edges) (v : Neighborhood (siteMass (n := n) p g) g p p) :
    lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(μ^2/2)) :=
  ShortTBR.graph_tail p μ hp h l u gaps n m hn g v

theorem uniform_gap (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y)
    (h : (corr y)^2 < 2*low y-(low y)^2) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧
      (∀ c : Cut, c.valid p p → μ ≤ E (scores c) id ∧
        ∀ m, risk c m ≤ Real.exp (-(m:ℝ)*(μ^2/2))) ∧
      (∀ n m : ℕ, 4 ≤ n → ∀ g, Neighborhood (siteMass (n := n) p g) g p p →
        lossRisk n m p g ≤ (2*(n:ℝ))^3 * Real.exp (-(m:ℝ)*(μ^2/2))) :=
  ShortTBR.uniform_gap y p hy he test h

theorem counterexample (p : ℝ) (hp : 0 < p) (h : p < 1/2) (bad : ¬ Region p) :
    ∃ n, (witness p n).valid p p ∧ E (scores (witness p n)) id < 0 :=
  ShortTBR.counterexample p hp h bad

end ShortTBRChallenge
