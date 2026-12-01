module
public import Mathlib
@[expose] public noncomputable section
namespace Dollo
open scoped BigOperators
def mean (M : ℕ) : ℝ := M/3
def mass (n k : ℕ) (p : ℝ) := (n.choose k : ℝ) * p^k * (1-p)^(n-k)
def cdf (n r : ℕ) (p : ℝ) := ∑ k ∈ Finset.range (r+1), mass n k p
def prev (n r : ℕ) (p : ℝ) := if r=0 then 0 else mass n (r-1) p
def poisMass (M k : ℕ) := Real.exp (-mean M) * mean M^k / k.factorial
def pois (M r : ℕ) := ∑ k ∈ Finset.range (r+1), poisMass M k
def fixed (M r n : ℕ) := cdf n r (mean M/n)
def firstFull (M : ℕ) := (4*M+2)/3
def tailSet (M r L : ℕ) := Set.range (fun j : ℕ => fixed M r (j+L))
def floorSet (M r : ℕ) := {z : ℝ | ∃ σ : ℝ, 0<σ ∧ σ≤1/4 ∧ z=cdf ⌊mean M/σ⌋₊ r σ}
def pLine (n : ℕ) (p₀ c q : ℝ) := p₀-c*q/n
def blend (n r : ℕ) (p₀ c q : ℝ) :=
  let p := pLine n p₀ c q
  cdf n r p-q*mass n r p
def slope (p q c A B : ℝ) := (c*(1-q)-(1-p))*A + (c*q-p)*B
end Dollo

namespace DolloChallenge
open Dollo Filter Set
open scoped BigOperators Topology

theorem lattice_gap (M r n : ℕ) (hr : 3*r<M) (hn : M<n) :
    mean M/(n+1:ℝ)<1/3 ∧ (1:ℝ)/3≤mean M-r := by
  sorry

theorem one_coin_identity (p q A B : ℝ) :
    slope p q 1 A B=(p-q)*(A-B) := by
  sorry

theorem general_derivative (n r : ℕ) (hn : n>0) (p₀ c q : ℝ) :
    let p := pLine n p₀ c q
    HasDerivAt (blend n r p₀ c)
      (slope p q c (mass (n-1) r p) (prev (n-1) r p)) q := by
  sorry

theorem fixed_derivative (M r n : ℕ) (hn : n>0) (hr : r≤n) (q : ℝ)
    (hp : 0<pLine n (mean M/n) 1 q) (hp1 : pLine n (mean M/n) 1 q<1) :
    let p := pLine n (mean M/n) 1 q
    deriv (blend n r (mean M/n) 1) q =
      (p-q)*mass n r p*(mean M-q-r)/(n*p*(1-p)) := by
  sorry

theorem derivative_sign (p q b n λ r : ℝ) (hpq : q<p) (hb : 0<b)
    (hn : 0<n) (hp : 0<p) (hp1 : p<1) :
    (0<(p-q)*b*(λ-q-r)/(n*p*(1-p)) ↔ r<λ-q) ∧
    ((p-q)*b*(λ-q-r)/(n*p*(1-p))<0 ↔ λ-q<r) := by
  sorry

theorem interpolation_endpoints (n r : ℕ) (hn : 0<n) (p₀ c h : ℝ)
    (hh : pLine n p₀ c h=h) :
    blend n r p₀ c 0=cdf n r p₀ ∧ blend n r p₀ c h=cdf (n+1) r h := by
  sorry

theorem cdf_at_or_after (n r : ℕ) (p : ℝ) (h : n≤r) : cdf n r p=1 := by
  sorry

theorem adjacent_order (M r n : ℕ) (hM : 0<M) (hn : M<n) :
    (3*r<M → fixed M r n < fixed M r (n+1)) ∧
    (M≤3*r → fixed M r (n+1) ≤ fixed M r n) ∧
    (M≤3*r → r≤n → fixed M r (n+1) < fixed M r n) := by
  sorry

theorem poisson_limit (M r : ℕ) :
    Tendsto (fixed M r) atTop (𝓝 (pois M r)) := by
  sorry

theorem tail_exact (M r L : ℕ) (hM : 0<M) (hL : M<L) :
    (3*r<M → IsLeast (tailSet M r L) (fixed M r L) ∧ fixed M r L<pois M r) ∧
    (M≤3*r → IsGLB (tailSet M r L) (pois M r) ∧ ∀ n, L≤n → pois M r<fixed M r n) := by
  sorry

theorem full_after_observed (M : ℕ) (hM : 0<M) : M<firstFull M := by
  sorry

theorem cap_coefficients (m δ : ℝ) (hm : 0<m) (hd : (1:ℝ)/3≤δ) (hd1 : δ<1) :
    0<m*(1-δ)/(m+δ) ∧ m*(1-δ)/(m+δ)<2/3 := by
  sorry

theorem cap_slope (p q c A B : ℝ) (hp : p≤1/4) (hq : 0≤q) (hpq : q≤p)
    (hc : 0≤c) (hc1 : c<2/3) (hA : 0≤A) (hB : 0≤B) :
    slope p q c A B≤0 := by
  sorry

theorem capped_cell (M r : ℕ) (hM : 0<M) (hmod : M%3≠0) :
    let m := 4*M/3
    fixed M r (m+1)≤cdf m r (1/4) ∧ (r≤m → fixed M r (m+1)<cdf m r (1/4)) := by
  sorry

theorem floor_dominance (M r : ℕ) (hM : 0<M) :
    tailSet M r (firstFull M) ⊆ floorSet M r ∧
    ∀ z∈floorSet M r, ∃ w∈tailSet M r (firstFull M), w≤z := by
  sorry

theorem floor_lower_equiv (M r : ℕ) (hM : 0<M) :
    lowerBounds (floorSet M r)=lowerBounds (tailSet M r (firstFull M)) ∧
    fixed M r (firstFull M) ∈ floorSet M r := by
  sorry

theorem floor_nonattainment (M r : ℕ) (hM : 0<M) (high : M≤3*r) :
    ∀ z∈floorSet M r, pois M r<z := by
  sorry

theorem exact_confidences (M r : ℕ) (hM : 0<M) :
    sInf (tailSet M r (M+1))=(if 3*r<M then fixed M r (M+1) else pois M r) ∧
    sInf (floorSet M r)=(if 3*r<M then fixed M r (firstFull M) else pois M r) := by
  sorry

theorem poisson_iff (M r : ℕ) (hM : 0<M) :
    (sInf (tailSet M r (M+1))=pois M r ↔ M≤3*r) ∧
    (sInf (floorSet M r)=pois M r ↔ M≤3*r) := by
  sorry

theorem rate_bounds (M r : ℕ) (hM : 0<M) :
    (∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
        |fixed M r n-pois M r-mean M*(r-mean M)*poisMass M r/(2*n)| ≤ C/(n:ℝ)^2) ∧
    (M=3*r → ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
        |fixed M r n-pois M r-mean M^2*poisMass M r/(12*(n:ℝ)^2)| ≤ C/(n:ℝ)^3) := by
  sorry

end DolloChallenge
