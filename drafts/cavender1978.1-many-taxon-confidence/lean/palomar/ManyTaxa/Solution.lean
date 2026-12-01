module
public import ManyTaxa.Main
public noncomputable section

namespace ManyTaxaChallenge
open ManyTaxa
open scoped BigOperators

theorem smallest_collection (n : ℕ) (hn : 4≤n) (t : Tree) (ht : good n t) :
    (∃ Q : Finset Quartet, defines n t Q ∧ Q.card=n-3 ∧ ∀ q∈Q, q.d=0) ∧
    ∀ Q : Finset Quartet, defines n t Q → n-3≤Q.card := by
  exact ManyTaxa.smallest_collection n hn t ht

theorem false_witness (n : ℕ) (t u : Tree) (Q : Finset Quartet) (hq : defines n t Q)
    (hu : good n u) (ne : clades u≠clades t) : ∃ q∈Q, ¬displays u q := by
  exact ManyTaxa.false_witness n t u Q hq hu ne

theorem certification {Ω : Type*} [DecidableEq Ω] (n : ℕ) (t u : Tree)
    (Q : Finset Quartet) (hq : defines n t Q) (hu : good n u) (ne : clades u≠clades t)
    (w : Ω → ℝ) (hw : ∀ z,0≤w z) (accept : Finset Ω) (pass : Quartet → Finset Ω)
    (gate : ∀ q∈Q, accept⊆pass q) (α : ℝ)
    (local : ∀ q∈Q, ¬displays u q → weight w (pass q)≤α) :
    weight w accept≤α := by
  exact ManyTaxa.certification n t u Q hq hu ne w hw accept pass gate α local

theorem integrate_training {S : Type*} [Fintype S] (w fail : S → ℝ) (α : ℝ)
    (hw : ∀ s,0≤w s) (sum1 : ∑ s,w s=1) (cond : ∀ s,fail s≤α) :
    ∑ s,w s*fail s≤α := by
  exact ManyTaxa.integrate_training w fail α hw sum1 cond

theorem discordant_bound (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hx1 : x≤1) (hy1 : y≤1) :
    (1-x)/2*((1-y)/2)≤1/4 := by
  exact ManyTaxa.discordant_bound x y hx hy hx1 hy1

theorem exact_binomial_cut (n : ℕ) (p p₀ α : ℝ) (hp : 0≤p) (hle : p≤p₀)
    (hp1 : p₀≤1) (ha : 0≤α) :
    (∑ k∈(Finset.range (n+1)).filter (fun k => tail n k p₀≤α),successes n k p)≤α := by
  exact ManyTaxa.exact_binomial_cut n p p₀ α hp hle hp1 ha

theorem sign_bias (plus minus : ℝ) (hp : 0≤plus) (hn : 0≤minus)
    (nonpos : 2*plus-2*minus≤0) (nz : 0<plus+minus) :
    plus/(plus+minus)≤1/2 := by
  exact ManyTaxa.sign_bias plus minus hp hn nonpos nz

theorem true_gap (a b c d s : ℝ) :
    (a*b)*(c*d)-(a*c*s)*(b*d*s)=productDelta (a*b*c*d) s ∧
    (a*b)*(c*d)-(a*d*s)*(b*c*s)=productDelta (a*b*c*d) s := by
  exact ManyTaxa.true_gap a b c d s

theorem positive_gap (H s : ℝ) (hH : 0<H) (hs : 0≤s) (hs1 : s<1) :
    0<productDelta H s := by
  exact ManyTaxa.positive_gap H s hH hs hs1

theorem local_sign_calibration (m : ℕ) (plus minus α : ℝ) (hp : 0≤plus) (hn : 0≤minus)
    (nonpos : 2*plus-2*minus≤0) (nz : 0<plus+minus) (hα : 0≤α) :
    (∑ u∈(Finset.range (m+1)).filter (fun u => signProb u m≤α),
        successes m u (plus/(plus+minus)))≤α := by
  exact ManyTaxa.local_sign_calibration m plus minus α hp hn nonpos nz hα

theorem margin_calibration (n : ℕ) (p α : ℝ) (hp : 0≤p) (hcap : p≤1/4) (hα : 0≤α) :
    (∑ k∈(Finset.range (n+1)).filter (fun k => passMargin n k α),successes n k p)≤α := by
  exact ManyTaxa.margin_calibration n p α hp hcap hα

theorem positive_sign_power (m : ℕ) (hm : 0<m) (plus minus α : ℝ) (hp : 0≤plus)
    (hn : 0≤minus) (total : plus+minus≤1) (ha : 0<α) (ha1 : α<1)
    (signal : Real.sqrt (8*Real.log (1/α)/m)<2*(plus-minus)) :
    signFail m plus minus α ≤
      Real.exp (-(m:ℝ)*(2*(plus-minus)-Real.sqrt (8*Real.log (1/α)/m))^2/8) := by
  exact ManyTaxa.positive_sign_power m hm plus minus α hp hn total ha ha1 signal

theorem aggregate_power (n m : ℕ) (α Δ : ℝ) (risk : Fin (2*(n-3)) → ℝ)
    (each : ∀ i, risk i≤Real.exp (-(m:ℝ)*(Δ-Real.sqrt (8*Real.log (1/α)/m))^2/8)) :
    ∑ i,risk i ≤ evidencePower n m α Δ := by
  exact ManyTaxa.aggregate_power n m α Δ risk each

theorem path_band_equivalence {E : Type*} [Fintype E] (q : E → ℝ) (h : ∀ e,0<q e)
    (L U : ℝ) (hL : 0<L) (hU : 0<U) :
    (L≤∏ e,q e ∧ (∏ e,q e)≤U) ↔
    (-Real.log U≤∑ e,-Real.log (q e) ∧ (∑ e,-Real.log (q e))≤-Real.log L) := by
  exact ManyTaxa.path_band_equivalence q h L U hL hU

theorem weighted_obstruction {E K : ℕ} (A : Fin K → Fin E → ℝ)
    (x : Fin E → ℝ) (b y : Fin K → ℝ) (hy : ∀ i,0≤y i)
    (ann : ∀ e,∑ i,y i*A i e=0) (ok : ∀ i,(∑ e,A i e*x e)≤b i) :
    0≤∑ i,y i*b i := by
  exact ManyTaxa.weighted_obstruction A x b y hy ann ok

theorem rational_certificates {E K : ℕ} (A : Fin K → Fin E → ℤ) (w : Fin K → ℚ)
    (hw : ∀ i,0<w i) : ¬feasible A w ↔
    ∃ y : Fin K → ℕ, certificate A w y ∧ (Finset.univ.filter (fun i => y i≠0)).card≤E+1 := by
  exact ManyTaxa.rational_certificates A w hw

theorem coverage_from_bands {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ) (hw : ∀ z,0≤w z)
    (band misses : Finset Ω) (subset : misses⊆band) (α : ℝ) (level : weight w band≤α) :
    weight w misses≤α := by
  exact ManyTaxa.coverage_from_bands w hw band misses subset α level

end ManyTaxaChallenge
