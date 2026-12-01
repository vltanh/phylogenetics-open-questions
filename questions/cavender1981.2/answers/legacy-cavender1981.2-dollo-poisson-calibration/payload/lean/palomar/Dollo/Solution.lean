module
public import Dollo.Main
public noncomputable section

namespace DolloChallenge
open Dollo Filter Set
open scoped BigOperators Topology

theorem lattice_gap (M r n : ℕ) (hr : 3*r<M) (hn : M<n) :
    mean M/(n+1:ℝ)<1/3 ∧ (1:ℝ)/3≤mean M-r := by
  exact Dollo.lattice_gap M r n hr hn

theorem one_coin_identity (p q A B : ℝ) :
    slope p q 1 A B=(p-q)*(A-B) := by
  exact Dollo.one_coin_identity p q A B

theorem general_derivative (n r : ℕ) (hn : n>0) (p₀ c q : ℝ) :
    let p := pLine n p₀ c q
    HasDerivAt (blend n r p₀ c)
      (slope p q c (mass (n-1) r p) (prev (n-1) r p)) q := by
  exact Dollo.general_derivative n r hn p₀ c q

theorem fixed_derivative (M r n : ℕ) (hn : n>0) (hr : r≤n) (q : ℝ)
    (hp : 0<pLine n (mean M/n) 1 q) (hp1 : pLine n (mean M/n) 1 q<1) :
    let p := pLine n (mean M/n) 1 q
    deriv (blend n r (mean M/n) 1) q =
      (p-q)*mass n r p*(mean M-q-r)/(n*p*(1-p)) := by
  exact Dollo.fixed_derivative M r n hn hr q hp hp1

theorem derivative_sign (p q b n λ r : ℝ) (hpq : q<p) (hb : 0<b)
    (hn : 0<n) (hp : 0<p) (hp1 : p<1) :
    (0<(p-q)*b*(λ-q-r)/(n*p*(1-p)) ↔ r<λ-q) ∧
    ((p-q)*b*(λ-q-r)/(n*p*(1-p))<0 ↔ λ-q<r) := by
  exact Dollo.derivative_sign p q b n λ r hpq hb hn hp hp1

theorem interpolation_endpoints (n r : ℕ) (hn : 0<n) (p₀ c h : ℝ)
    (hh : pLine n p₀ c h=h) :
    blend n r p₀ c 0=cdf n r p₀ ∧ blend n r p₀ c h=cdf (n+1) r h := by
  exact Dollo.interpolation_endpoints n r hn p₀ c h hh

theorem cdf_at_or_after (n r : ℕ) (p : ℝ) (h : n≤r) : cdf n r p=1 := by
  exact Dollo.cdf_at_or_after n r p h

theorem adjacent_order (M r n : ℕ) (hM : 0<M) (hn : M<n) :
    (3*r<M → fixed M r n < fixed M r (n+1)) ∧
    (M≤3*r → fixed M r (n+1) ≤ fixed M r n) ∧
    (M≤3*r → r≤n → fixed M r (n+1) < fixed M r n) := by
  exact Dollo.adjacent_order M r n hM hn

theorem poisson_limit (M r : ℕ) :
    Tendsto (fixed M r) atTop (𝓝 (pois M r)) := by
  exact Dollo.poisson_limit M r

theorem tail_exact (M r L : ℕ) (hM : 0<M) (hL : M<L) :
    (3*r<M → IsLeast (tailSet M r L) (fixed M r L) ∧ fixed M r L<pois M r) ∧
    (M≤3*r → IsGLB (tailSet M r L) (pois M r) ∧ ∀ n, L≤n → pois M r<fixed M r n) := by
  exact Dollo.tail_exact M r L hM hL

theorem full_after_observed (M : ℕ) (hM : 0<M) : M<firstFull M := by
  exact Dollo.full_after_observed M hM

theorem cap_coefficients (m δ : ℝ) (hm : 0<m) (hd : (1:ℝ)/3≤δ) (hd1 : δ<1) :
    0<m*(1-δ)/(m+δ) ∧ m*(1-δ)/(m+δ)<2/3 := by
  exact Dollo.cap_coefficients m δ hm hd hd1

theorem cap_slope (p q c A B : ℝ) (hp : p≤1/4) (hq : 0≤q) (hpq : q≤p)
    (hc : 0≤c) (hc1 : c<2/3) (hA : 0≤A) (hB : 0≤B) :
    slope p q c A B≤0 := by
  exact Dollo.cap_slope p q c A B hp hq hpq hc hc1 hA hB

theorem capped_cell (M r : ℕ) (hM : 0<M) (hmod : M%3≠0) :
    let m := 4*M/3
    fixed M r (m+1)≤cdf m r (1/4) ∧ (r≤m → fixed M r (m+1)<cdf m r (1/4)) := by
  exact Dollo.capped_cell M r hM hmod

theorem floor_dominance (M r : ℕ) (hM : 0<M) :
    tailSet M r (firstFull M) ⊆ floorSet M r ∧
    ∀ z∈floorSet M r, ∃ w∈tailSet M r (firstFull M), w≤z := by
  exact Dollo.floor_dominance M r hM

theorem floor_lower_equiv (M r : ℕ) (hM : 0<M) :
    lowerBounds (floorSet M r)=lowerBounds (tailSet M r (firstFull M)) ∧
    fixed M r (firstFull M) ∈ floorSet M r := by
  exact Dollo.floor_lower_equiv M r hM

theorem floor_nonattainment (M r : ℕ) (hM : 0<M) (high : M≤3*r) :
    ∀ z∈floorSet M r, pois M r<z := by
  exact Dollo.floor_nonattainment M r hM high

theorem exact_confidences (M r : ℕ) (hM : 0<M) :
    sInf (tailSet M r (M+1))=(if 3*r<M then fixed M r (M+1) else pois M r) ∧
    sInf (floorSet M r)=(if 3*r<M then fixed M r (firstFull M) else pois M r) := by
  exact Dollo.exact_confidences M r hM

theorem poisson_iff (M r : ℕ) (hM : 0<M) :
    (sInf (tailSet M r (M+1))=pois M r ↔ M≤3*r) ∧
    (sInf (floorSet M r)=pois M r ↔ M≤3*r) := by
  exact Dollo.poisson_iff M r hM

theorem rate_bounds (M r : ℕ) (hM : 0<M) :
    (∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
        |fixed M r n-pois M r-mean M*(r-mean M)*poisMass M r/(2*n)| ≤ C/(n:ℝ)^2) ∧
    (M=3*r → ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
        |fixed M r n-pois M r-mean M^2*poisMass M r/(12*(n:ℝ)^2)| ≤ C/(n:ℝ)^3) := by
  exact Dollo.rate_bounds M r hM

end DolloChallenge
