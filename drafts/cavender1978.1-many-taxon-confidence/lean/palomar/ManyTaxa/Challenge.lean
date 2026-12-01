module
public import Mathlib
@[expose] public noncomputable section
namespace ManyTaxa
open scoped BigOperators
inductive Tree where
 | tip (i : ℕ)
 | fork (left right : Tree)
deriving DecidableEq
def labels : Tree → List ℕ
 | .tip i => [i]
 | .fork l r => labels l ++ labels r
def clades : Tree → Finset (Finset ℕ)
 | .tip i => {{i}}
 | .fork l r => insert (labels (.fork l r)).toFinset (clades l ∪ clades r)
def good (n : ℕ) (t : Tree) :=
  (labels t).Nodup ∧ (labels t).toFinset = (Finset.range n).erase 0
structure Quartet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq
def legal (n : ℕ) (q : Quartet) :=
  [q.a,q.b,q.c,q.d].Nodup ∧ ∀ i∈[q.a,q.b,q.c,q.d], i<n
def separates (s : Finset ℕ) (a b c d : ℕ) :=
  a∈s ∧ b∈s ∧ c∉s ∧ d∉s
def displays (t : Tree) (q : Quartet) :=
  ∃ s∈clades t, separates s q.a q.b q.c q.d ∨ separates s q.c q.d q.a q.b
def defines (n : ℕ) (t : Tree) (Q : Finset Quartet) :=
  (∀ q∈Q, legal n q ∧ displays t q) ∧
  ∀ t', good n t' → (∀ q∈Q, displays t' q) → clades t'=clades t

def weight {Ω : Type*} (w : Ω → ℝ) (s : Finset Ω) := ∑ z∈s,w z
def successes (n i : ℕ) (p : ℝ) := (n.choose i : ℝ)*p^i*(1-p)^(n-i)
def tail (n k : ℕ) (p : ℝ) := ∑ i ∈ Finset.Icc k n, successes n i p
def signProb (u v : ℕ) := tail v u (1/2)
def signMass (m v u : ℕ) (plus minus : ℝ) :=
  (m.choose v:ℝ)*(v.choose u:ℝ)*plus^u*minus^(v-u)*(1-plus-minus)^(m-v)
def signFail (m : ℕ) (plus minus α : ℝ) :=
  ∑ v∈Finset.range (m+1), ∑ u∈(Finset.range (v+1)).filter (fun u => α<signProb u v),
    signMass m v u plus minus
def evidencePower (n m : ℕ) (α Δ : ℝ) :=
  2*(n-3:ℕ)*Real.exp (-(m:ℝ)*(Δ-Real.sqrt (8*Real.log (1/α)/m))^2/8)
def passMargin (n k : ℕ) (α : ℝ) := tail n k (1/4)≤α
def productDelta (H s : ℝ) := H-H*s^2
def feasible {E K : ℕ} (A : Fin K → Fin E → ℤ) (w : Fin K → ℚ) :=
  ∃ x : Fin E → ℝ, ∀ i, (∑ e,(A i e:ℝ)*x e)≤Real.log (w i)
def certificate {E K : ℕ} (A : Fin K → Fin E → ℤ) (w : Fin K → ℚ)
    (y : Fin K → ℕ) :=
  (∀ e, ∑ i,(y i:ℤ)*A i e=0) ∧ (∏ i,w i^(y i))<1
end ManyTaxa

namespace ManyTaxaChallenge
open ManyTaxa
open scoped BigOperators

theorem smallest_collection (n : ℕ) (hn : 4≤n) (t : Tree) (ht : good n t) :
    (∃ Q : Finset Quartet, defines n t Q ∧ Q.card=n-3 ∧ ∀ q∈Q, q.d=0) ∧
    ∀ Q : Finset Quartet, defines n t Q → n-3≤Q.card := by
  sorry

theorem false_witness (n : ℕ) (t u : Tree) (Q : Finset Quartet) (hq : defines n t Q)
    (hu : good n u) (ne : clades u≠clades t) : ∃ q∈Q, ¬displays u q := by
  sorry

theorem certification {Ω : Type*} [DecidableEq Ω] (n : ℕ) (t u : Tree)
    (Q : Finset Quartet) (hq : defines n t Q) (hu : good n u) (ne : clades u≠clades t)
    (w : Ω → ℝ) (hw : ∀ z,0≤w z) (accept : Finset Ω) (pass : Quartet → Finset Ω)
    (gate : ∀ q∈Q, accept⊆pass q) (α : ℝ)
    (level : ∀ q∈Q, ¬displays u q → weight w (pass q)≤α) :
    weight w accept≤α := by
  sorry

theorem integrate_training {S : Type*} [Fintype S] (w fail : S → ℝ) (α : ℝ)
    (hw : ∀ s,0≤w s) (sum1 : ∑ s,w s=1) (cond : ∀ s,fail s≤α) :
    ∑ s,w s*fail s≤α := by
  sorry

theorem discordant_bound (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hx1 : x≤1) (hy1 : y≤1) :
    (1-x)/2*((1-y)/2)≤1/4 := by
  sorry

theorem exact_binomial_cut (n : ℕ) (p p₀ α : ℝ) (hp : 0≤p) (hle : p≤p₀)
    (hp1 : p₀≤1) (ha : 0≤α) :
    (∑ k∈(Finset.range (n+1)).filter (fun k => tail n k p₀≤α),successes n k p)≤α := by
  sorry

theorem sign_bias (plus minus : ℝ) (hp : 0≤plus) (hn : 0≤minus)
    (nonpos : 2*plus-2*minus≤0) (nz : 0<plus+minus) :
    plus/(plus+minus)≤1/2 := by
  sorry

theorem true_gap (a b c d s : ℝ) :
    (a*b)*(c*d)-(a*c*s)*(b*d*s)=productDelta (a*b*c*d) s ∧
    (a*b)*(c*d)-(a*d*s)*(b*c*s)=productDelta (a*b*c*d) s := by
  sorry

theorem positive_gap (H s : ℝ) (hH : 0<H) (hs : 0≤s) (hs1 : s<1) :
    0<productDelta H s := by
  sorry

theorem local_sign_calibration (m : ℕ) (plus minus α : ℝ) (hp : 0≤plus) (hn : 0≤minus)
    (nonpos : 2*plus-2*minus≤0) (nz : 0<plus+minus) (hα : 0≤α) :
    (∑ u∈(Finset.range (m+1)).filter (fun u => signProb u m≤α),
        successes m u (plus/(plus+minus)))≤α := by
  sorry

theorem margin_calibration (n : ℕ) (p α : ℝ) (hp : 0≤p) (hcap : p≤1/4) (hα : 0≤α) :
    (∑ k∈(Finset.range (n+1)).filter (fun k => passMargin n k α),successes n k p)≤α := by
  sorry

theorem positive_sign_power (m : ℕ) (hm : 0<m) (plus minus α : ℝ) (hp : 0≤plus)
    (hn : 0≤minus) (total : plus+minus≤1) (ha : 0<α) (ha1 : α<1)
    (signal : Real.sqrt (8*Real.log (1/α)/m)<2*(plus-minus)) :
    signFail m plus minus α ≤
      Real.exp (-(m:ℝ)*(2*(plus-minus)-Real.sqrt (8*Real.log (1/α)/m))^2/8) := by
  sorry

theorem aggregate_power (n m : ℕ) (α Δ : ℝ) (risk : Fin (2*(n-3)) → ℝ)
    (each : ∀ i, risk i≤Real.exp (-(m:ℝ)*(Δ-Real.sqrt (8*Real.log (1/α)/m))^2/8)) :
    ∑ i,risk i ≤ evidencePower n m α Δ := by
  sorry

theorem path_band_equivalence {E : Type*} [Fintype E] (q : E → ℝ) (h : ∀ e,0<q e)
    (L U : ℝ) (hL : 0<L) (hU : 0<U) :
    (L≤∏ e,q e ∧ (∏ e,q e)≤U) ↔
    (-Real.log U≤∑ e,-Real.log (q e) ∧ (∑ e,-Real.log (q e))≤-Real.log L) := by
  sorry

theorem weighted_obstruction {E K : ℕ} (A : Fin K → Fin E → ℝ)
    (x : Fin E → ℝ) (b y : Fin K → ℝ) (hy : ∀ i,0≤y i)
    (ann : ∀ e,∑ i,y i*A i e=0) (ok : ∀ i,(∑ e,A i e*x e)≤b i) :
    0≤∑ i,y i*b i := by
  sorry

theorem rational_certificates {E K : ℕ} (A : Fin K → Fin E → ℤ) (w : Fin K → ℚ)
    (hw : ∀ i,0<w i) : ¬feasible A w ↔
    ∃ y : Fin K → ℕ, certificate A w y ∧ (Finset.univ.filter (fun i => y i≠0)).card≤E+1 := by
  sorry

theorem coverage_from_bands {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ) (hw : ∀ z,0≤w z)
    (band misses : Finset Ω) (subset : misses⊆band) (α : ℝ) (level : weight w band≤α) :
    weight w misses≤α := by
  sorry

end ManyTaxaChallenge
