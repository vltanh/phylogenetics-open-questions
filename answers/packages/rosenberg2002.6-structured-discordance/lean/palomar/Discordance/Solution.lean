module

public import Discordance.ClockPosterior
public import Discordance.Exceptions
public import Discordance.Alias
public import Discordance.Attribution
public import Discordance.Exposure
public import Discordance.Posterior
public import Discordance.Visible
public import Discordance.Sharp
public import Discordance.Design
public import Discordance.Estimation

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Discordance
open Finset
open scoped Classical

theorem clock_equation {S : Type*} [Fintype S]
    (A : S → S → ℝ) (ha : ∀ i j, 0 ≤ A i j) (s : ℝ) (hs : 0 < s)
    (f u : S → ℝ) : clockMap A s u = s • f ↔ u = clockValue A s f := by
  exact Discordance.Proof.clock_equation A ha s hs f u

theorem clock_law {S Y : Type*} [Fintype S] [Fintype Y]
    (A : S → S → ℝ) (ha : ∀ i j, 0 ≤ A i j) (p : S → ℝ) (hp : probLaw p)
    (s : ℝ) (hs : 0 < s) (f : Y → S → ℝ) (hf : ∀ i, probLaw (fun y => f y i)) :
    probLaw fun y => clockCurve A p (f y) s := by
  exact Discordance.Proof.clock_law A ha p hp s hs f hf

theorem resolvent_span {V I : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Fintype I]
    (Q : V →ₗ[ℝ] V) (e v : V) (he : e ≠ 0) (hq : Q e = 0)
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hcard : Module.finrank ℝ V ≤ Fintype.card I + 1)
    (x : I → V) (hr : ∀ i, Q (x i) = s i • x i - s i • v)
    (L : V →ₗ[ℝ] ℝ) (hle : L e = 0) (hl : ∀ i, L (x i) = 0)
    (t : ℝ) (hinj : Function.Injective (t • (LinearMap.id : V →ₗ[ℝ] V) - Q))
    (y : V) (hy : Q y = t • y - t • v) : L y = 0 := by
  exact Discordance.Proof.resolvent_span Q e v he hq s hs hi hcard x hr L hle hl t hinj y hy

theorem clock_cutoff {S T I : Type*} [Fintype S] [Fintype T] [Fintype I]
    (A : S → S → ℝ) (B : T → T → ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (p f : S → ℝ) (q g : T → ℝ) (hp : probLaw p) (hq : probLaw q)
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hcard : Fintype.card S + Fintype.card T ≤ Fintype.card I + 1) :
    (∀ i, clockCurve A p f (s i) = clockCurve B q g (s i)) ↔
    ∀ t, 0 < t → clockCurve A p f t = clockCurve B q g t := by
  exact Discordance.Proof.clock_cutoff A B ha hb p f q g hp hq s hs hi hcard

theorem clock_conditional {S : Type*} [Fintype S]
    (A : S → S → ℝ) (ha : ∀ i j, 0 ≤ A i j) (p : S → ℝ)
    (hp : probLaw p) (f g : S → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ f i)
    (s : ℝ) (hs : 0 < s) (hd : 0 < clockCurve A p f s) :
    clockCurve A p g s / clockCurve A p f s ∈ Set.Icc (0 : ℝ) 1 ∧
    clockCurve A p g s / clockCurve A p f s * clockCurve A p f s = clockCurve A p g s := by
  exact Discordance.Proof.clock_conditional A ha p hp f g hg s hs hd

theorem clock_posterior {S T I : Type*} [Fintype S] [Fintype T] [Fintype I]
    (A : S → S → ℝ) (B : T → T → ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (p f g : S → ℝ) (q f' g' : T → ℝ) (hp : probLaw p) (hq : probLaw q)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ f i) (hg' : ∀ i, 0 ≤ g' i ∧ g' i ≤ f' i)
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hcard : Fintype.card S + Fintype.card T ≤ Fintype.card I + 1)
    (hm : ∀ i, clockCurve A p f (s i) = clockCurve B q f' (s i)) :
    (∀ i, clockCurve A p g (s i) = clockCurve B q g' (s i)) ↔
    ∀ t, 0 < t → 0 < clockCurve A p f t →
      clockCurve A p g t / clockCurve A p f t = clockCurve B q g' t / clockCurve B q f' t := by
  exact Discordance.Proof.clock_posterior A B ha hb p f g q f' g' hp hq hg hg' s hs hi hcard hm

theorem triplet_frequency (c a b u v s : ℝ) (hc : 0 < c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 < s) :
    clockValue (pairRates c a b) s (pairCalls u v) 0 = tripletCurve c a b u v s ∧
    clockValue (pairRates c a b) s (pairCalls u v) 1 =
      tripletCurve c a b u v s - c*v/(s+(c+a+b)) := by
  exact Discordance.Proof.triplet_frequency c a b u v s hc ha hb hs

theorem calibration_range (u v ρ : ℝ) :
    calibration u v ρ ↔
      0 ≤ v ∧ max 0 (max (1-3*u) ((3*u-1)/2)) ≤ ρ ∧ ρ ≤ 1-v := by
  exact Discordance.Proof.calibration_range u v ρ

theorem triplet_recovery {I : Type*} [Fintype I]
    (c a b u v c' a' b' u' v' : ℝ) (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b)
    (hv : v ≠ 0) (hg : a ≠ 2*b)
    (hc' : 0 < c') (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hn : 5 ≤ Fintype.card I)
    (h : ∀ i, tripletCurve c a b u v (s i) = tripletCurve c' a' b' u' v' (s i)) :
    c = c' ∧ a = a' ∧ b = b' ∧ u = u' ∧ v = v' := by
  exact Discordance.Proof.triplet_recovery c a b u v c' a' b' u' v' hc ha hb hv hg hc' ha' hb' s hs hi hn h

theorem exchange_criterion {I : Type*} [Fintype I]
    (c a b u v ρ : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : calibration u v ρ)
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hn : 5 ≤ Fintype.card I) :
    (∀ c' a' b' u' v' ρ' : ℝ, 0 < c' → 0 ≤ a' → 0 ≤ b' → calibration u' v' ρ' →
      (∀ i, tripletCurve c a b u v (s i) = tripletCurve c' a' b' u' v' (s i)) →
      a = a' ∧ b = b') ↔ 0 < v ∧ 0 < a ∧ a ≠ 2*b := by
  exact Discordance.Proof.exchange_criterion c a b u v ρ hc ha hb hk s hs hi hn

theorem triplet_alias (r t u w : ℝ) (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hw : 0 < w) :
    ∃ a b U v a' b' U' v' : ℝ,
      (0 < a ∧ 0 < b ∧ 0 < v ∧ a ≠ 2*b ∧ calibration U v (1/4)) ∧
      (0 < a' ∧ 0 < b' ∧ 0 < v' ∧ a' ≠ 2*b' ∧ calibration U' v' (1/4)) ∧
      a' < a ∧ b < b' ∧
      ∀ s, s = r ∨ s = t ∨ s = u ∨ s = w →
        tripletCurve 1 a b U v s = tripletCurve 2 a' b' U' v' s := by
  exact Discordance.Proof.triplet_alias r t u w hr ht hu hw

theorem causes_split (c a b u v s ρ ν q : ℝ)
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s)
    (hu : u = (1-ρ)/3 + ρ*q) (hv : v = (1-ρ)*ν) :
    causes c a b u v s ρ =
      ![ρ*(1-q),
        a/(s+c+a)*(1-ρ)*(1-(tripletCurve c a b (1/3) ν s - c*ν/(s+(c+a+b)))),
        s/(s+c+a)*(1-ρ)*(2/3)*((2+ν)/3),
        (c+s/3)/(s+c+a)*(1-ρ)*(2*(1-ν)/3)] := by
  exact Discordance.Proof.causes_split c a b u v s ρ ν q hc ha hb hs hu hv

theorem causes_law (c a b u v s ρ : ℝ) (hc : 0 < c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 < s) (hk : calibration u v ρ)
    (hd : tripletCurve c a b u v s < 1) :
    probLaw (causeLaw c a b u v s ρ) := by
  exact Discordance.Proof.causes_law c a b u v s ρ hc ha hb hs hk hd

theorem triplet_attribution {I : Type*} [Fintype I]
    (c a b u v t : ℝ) (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b)
    (hv : 0 < v) (hg : a ≠ 2*b) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hi : Function.Injective s) (hn : 5 ≤ Fintype.card I)
    (ht : 0 < t) (hd : tripletCurve c a b u v t < 1) (θ : Fin 4 → ℝ) :
    (∃ c' a' b' u' v' ρ : ℝ, 0 < c' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧ calibration u' v' ρ ∧
      (∀ i, tripletCurve c a b u v (s i) = tripletCurve c' a' b' u' v' (s i)) ∧
      θ = causeLaw c' a' b' u' v' t ρ) ↔
    probLaw θ ∧ θ ∈ causeLaw c a b u v t '' Set.Icc (max 0 (max (1-3*u) ((3*u-1)/2))) (1-v) := by
  exact Discordance.Proof.triplet_attribution c a b u v t hc ha hb hv hg s hs hi hn ht hd θ

theorem coupling_mismatch_lower {T : Type*} [Fintype T] [DecidableEq T]
    (x : T → T → ℝ) (k q p : T → ℝ)
    (hc : coupling x q p) (hk : ∀ t, k t ≤ q t) :
    positiveExcess k p ≤ mismatch x := by
  exact Discordance.Proof.coupling_mismatch_lower x k q p hc hk

theorem attain_mandatory_mismatch {T : Type*} [Fintype T] [DecidableEq T]
    (k p : T → ℝ) (hp : probLaw p)
    (hk : ∀ t, 0 ≤ k t) (hks : ∑ t, k t ≤ 1) :
    ∃ q : T → ℝ, ∃ x : T → T → ℝ,
      (∀ t, k t ≤ q t) ∧ coupling x q p ∧
      mismatch x = positiveExcess k p := by
  exact Discordance.Proof.attain_mandatory_mismatch k p hp hk hks

theorem sharp_bounded_exchange {T : Type*} [Fintype T] [DecidableEq T]
    (a b p : T → ℝ) (ha : probLaw a) (hb : probLaw b) (hp : probLaw p)
    {R γ E : ℝ} (hR : 0 ≤ R ∧ R < 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) :
    (∃ ρ : ℝ, ∃ c : T → ℝ, ∃ x : T → T → ℝ,
      (0 ≤ ρ ∧ ρ ≤ R) ∧ probLaw c ∧ coupling x (observedTruth ρ γ a b c) p ∧
      mismatch x ≤ E) ↔ positiveExcess (mandatory R γ a b) p ≤ E := by
  exact Discordance.Proof.sharp_bounded_exchange a b p ha hb hp hR hγ

theorem exchange_interval {T : Type*} [Fintype T]
    (a b p : T → ℝ) (R E : ℝ) :
    let F := {g : ℝ | (0 ≤ g ∧ g ≤ 1) ∧ positiveExcess (mandatory R g a b) p ≤ E}
    F.Nonempty → ∃ l u, l ≤ u ∧ F = Set.Icc l u := by
  exact Discordance.Proof.exchange_interval a b p R E

theorem binary_cost {p m R : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hm : 0 ≤ m ∧ m ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1) :
    let u := (1 - R) * m - p
    let v := (1 - R) * (1 - m) - (1 - p)
    max 0 u + max 0 v = max 0 (max u v) ∧ max 0 (max u v) ∈ Set.Icc (0 : ℝ) 1 := by
  exact Discordance.Proof.binary_cost hp hm hR

theorem binary_concordance_interval {p m R E : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) (hm : 0 ≤ m ∧ m ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1) (hE : 0 ≤ E) :
    max 0 ((1 - R) * m - p) + max 0 ((1 - R) * (1 - m) - (1 - p)) ≤ E ↔
    p - R - E ≤ (1 - R) * m ∧ (1 - R) * m ≤ p + E := by
  exact Discordance.Proof.binary_concordance_interval hp hm hR hE

theorem sharp_joint {T : Type*} [Fintype T] [DecidableEq T]
    (a b p : T → ℝ) (ha : probLaw a) (hb : probLaw b) (hp : probLaw p)
    {R γ E : ℝ} (hR : 0 ≤ R ∧ R < 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) :
    (∃ x, generates a b p R E γ x) ↔ positiveExcess (mandatory R γ a b) p ≤ E := by
  exact Discordance.Proof.sharp_joint a b p ha hb hp hR hγ

theorem table_equivalence {T : Type*} [Fintype T] [DecidableEq T]
    (a b p : T → ℝ) (ha : probLaw a) (hb : probLaw b) (hp : probLaw p)
    {R γ E : ℝ} (hR : R < 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) (x : Joint T) :
    generates a b p R E γ x ↔ x ∈ band a b p p R E ∧ fixes γ x := by
  exact Discordance.Proof.table_equivalence a b p ha hb hp hR hγ x

theorem table_fraction {T : Type*} [Fintype T] [DecidableEq T]
    {a b lo hi : T → ℝ} {R E : ℝ} (hR : R < 1) {x : Joint T}
    (hx : x ∈ band a b lo hi R E) :
    ∃! γ, (0 ≤ γ ∧ γ ≤ 1) ∧ fixes γ x := by
  exact Discordance.Proof.table_fraction hR hx

theorem sharp_attribution {T : Type*} [Fintype T] [DecidableEq T]
    (a b lo hi : T → ℝ) (R E : ℝ) (D : Finset T)
    (g : Joint T) (h : (band a b lo hi R E).Nonempty) (hd : 0 < ∑ y ∈ D, lo y) :
    ∃ l u, l ≤ u ∧ posterior D g '' (band a b lo hi R E) = Set.Icc l u := by
  exact Discordance.Proof.sharp_attribution a b lo hi R E D g h hd

theorem fixed_attribution {T : Type*} [Fintype T] [DecidableEq T]
    (a b lo hi : T → ℝ) (R E γ : ℝ) (D : Finset T) (g : Joint T)
    (h : (band a b lo hi R E ∩ {x | fixes γ x}).Nonempty)
    (hd : 0 < ∑ y ∈ D, lo y) :
    ∃ l u, l ≤ u ∧ posterior D g '' (band a b lo hi R E ∩ {x | fixes γ x}) = Set.Icc l u := by
  exact Discordance.Proof.fixed_attribution a b lo hi R E γ D g h hd

theorem exposure_increment (A B C ρ z z₀ : ℝ) (j : ℕ) :
    exposed A B C ρ z z₀ (j+1) - exposed A B C ρ z z₀ j =
      (1 - ρ) * z₀ * z ^ j * (1 - z) * (B - A) := by
  exact Discordance.Proof.exposure_increment A B C ρ z z₀ j

theorem three_exposure_decay (A B C ρ z z₀ : ℝ)
    (hcontrast : (1 - ρ) * z₀ * (1 - z) * (B-A) ≠ 0) :
    (exposed A B C ρ z z₀ 2 - exposed A B C ρ z z₀ 1) /
      (exposed A B C ρ z z₀ 1 - exposed A B C ρ z z₀ 0) = z := by
  exact Discordance.Proof.three_exposure_decay A B C ρ z z₀ hcontrast

theorem recover_hazard (A B C ρ κ s Δ : ℝ)
    (h : A ≠ B) (hρ : ρ < 1) (hκ : 0 < κ) (hΔ : 0 < Δ) :
    let p := exposed A B C ρ (Real.exp (-κ*Δ)) (Real.exp (-κ*s))
    p 1 ≠ p 0 ∧ -Real.log ((p 2 - p 1)/(p 1 - p 0))/Δ = κ := by
  exact Discordance.Proof.recover_hazard A B C ρ κ s Δ h hρ hκ hΔ

theorem two_exposure_alias (A B C ρ z newZ : ℝ) (hz : newZ ≠ 1)
    (newρ : ℝ) (hρ : newρ = 1 - (1 - ρ) * (1 - z) / (1 - newZ))
    (hnz : newρ ≠ 0) (newC : ℝ)
    (hc : newC = (exposed A B C ρ z 1 0 - (1 - newρ) * A) / newρ) :
    ∀ j : Fin 2,
      exposed A B C ρ z 1 j.val = exposed A B newC newρ newZ 1 j.val := by
  exact Discordance.Proof.two_exposure_alias A B C ρ z newZ hz newρ hρ hnz newC hc

theorem two_exposure_law {T : Type*} [Fintype T] (a b c : T → ℝ)
    (ha : probLaw a) (hc : probLaw c)
    {ρ z z' : ℝ} (hr : 0 ≤ ρ ∧ ρ < 1) (hz : z < 1) (hf : z' < z) :
    ∃ ρ' c', ρ < ρ' ∧ ρ' < 1 ∧ probLaw c' ∧
      ∀ i : T, ∀ j : Fin 2,
        exposed (a i) (b i) (c i) ρ z 1 j.val = exposed (a i) (b i) (c' i) ρ' z' 1 j.val := by
  exact Discordance.Proof.two_exposure_law a b c ha hc hr hz hf

theorem positive_exposure_ratio_interval {d₁ d₂ h x y : ℝ}
    (h₀ : 0 ≤ h) (hd : 2*h < d₁)
    (hx : |x-d₁| ≤ 2*h) (hy : |y-d₂| ≤ 2*h) (hypos : 0 ≤ y) :
    (d₂-2*h)/(d₁+2*h) ≤ y/x ∧ y/x ≤ (d₂+2*h)/(d₁-2*h) := by
  exact Discordance.Proof.positive_exposure_ratio_interval h₀ hd hx hy hypos

theorem recover_response {I : Type*} [DecidableEq I]
    (f : Finset I → ℝ) (B : Finset I) :
    subsetSum (contrast f) B = f B := by
  exact Discordance.Proof.recover_response f B

theorem recover_contrast {I : Type*} [DecidableEq I]
    (f : Finset I → ℝ) (S : Finset I) :
    contrast (subsetSum f) S = f S := by
  exact Discordance.Proof.recover_contrast f S

theorem pattern_prob {I : Type*} [DecidableEq I] [Fintype I]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : probLaw (patternMass p) := by
  exact Discordance.Proof.pattern_prob p hp

theorem expected_contrast {I : Type*} [DecidableEq I] [Fintype I]
    (p : I → ℝ) (f : Finset I → ℝ) :
    expected p f = ∑ S, (∏ i ∈ S, p i) * contrast f S := by
  exact Discordance.Proof.expected_contrast p f

theorem observation_sum {I J : Type*} [Fintype J] [Fintype I] [DecidableEq I]
    (x : I → J → ℝ) (f : Finset I → ℝ)
    (U : Finset (J → ℝ)) (hu : nodes x ⊆ U) (n : J → ℕ) :
    observation x f n = ∑ u ∈ U, moment u n * spectrum x f u := by
  exact Discordance.Proof.observation_sum x f U hu n

theorem mechanism_law {I Y : Type*} [Fintype Y]
    {O G X : Type*} [Fintype O] [Fintype G] [Fintype X]
    (M : Mechanism I O G X Y) : valid (historyKernel M) := by
  exact Discordance.Proof.mechanism_law M

theorem observation_law {I J H Y : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J]
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (K : History I H Y) (hk : valid K) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) :
    probLaw (dataLaw a K t) := by
  exact Discordance.Proof.observation_law a ha K hk t ht

theorem attribution_law {I J H Y : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J]
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (D : Finset Y) (g K : History I H Y) (hk : valid K)
    (hg : ∀ B h y, 0 ≤ g B h y ∧ g B h y ≤ 1)
    (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) (hd : 0 < ∑ y ∈ D, dataLaw a K t y) :
    attribution a D g K t ∈ Set.Icc (0 : ℝ) 1 ∧
    attribution a D g K t * (∑ y ∈ D, dataLaw a K t y) = responseAt a (marked D g K) t := by
  exact Discordance.Proof.attribution_law a ha D g K hk hg t ht hd

theorem separate_weights {J : Type*} [Fintype J]
    (U : Finset (J → ℝ)) (w : (J → ℝ) → ℝ)
    (hm : ∀ n, degreeOf n < U.card → ∑ x ∈ U, moment x n * w x = 0) :
    ∀ u ∈ U, w u = 0 := by
  exact Discordance.Proof.separate_weights U w hm

theorem spectral_match {I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]
    (x : I → J → ℝ) (y : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    (∀ n, degreeOf n < (nodes x ∪ nodes y).card → observation x f n = observation y g n) ↔
    spectrum x f = spectrum y g := by
  exact Discordance.Proof.spectral_match x y f g

theorem panel_match {I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]
    (x : I → J → ℝ) (y : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    observation x f = observation y g ↔ spectrum x f = spectrum y g := by
  exact Discordance.Proof.panel_match x y f g

theorem panel_cutoff {I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]
    (x : I → J → ℝ) (y : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    (∀ n, degreeOf n ≤ 2^Fintype.card I + 2^Fintype.card K - 2 →
      observation x f n = observation y g n) ↔ observation x f = observation y g := by
  exact Discordance.Proof.panel_cutoff x y f g

theorem real_cutoff {I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]
    (a : I → J → ℝ) (b : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    (∀ n, degreeOf n ≤ 2^Fintype.card I + 2^Fintype.card K - 2 →
      observation (survival a) f n = observation (survival b) g n) ↔
    (∀ t : J → ℝ, (∀ j, 0 ≤ t j) → responseAt a f t = responseAt b g t) := by
  exact Discordance.Proof.real_cutoff a b f g

theorem sampling_lower_bound {I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]
    {T : Type*} [Fintype T]
    (a : I → J → ℝ) (b : K → J → ℝ) (grid : T → J → ℝ)
    (h : Fintype.card T < (nodes (survival a) ∪ nodes (survival b)).card) :
    ∃ (F : Finset I → ℝ) (G : Finset K → ℝ), (∀ B, 0 < F B ∧ F B < 1) ∧
      (∀ B, 0 < G B ∧ G B < 1) ∧ (∀ k, responseAt a F (grid k) = responseAt b G (grid k)) ∧
      ∃ n, degreeOf n < (nodes (survival a) ∪ nodes (survival b)).card ∧
        observation (survival a) F n ≠ observation (survival b) G n := by
  exact Discordance.Proof.sampling_lower_bound a b grid h

theorem rate_locus {I K J : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype J]
    (a : I → J → ℝ) (b : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    observation (survival a) f = observation (survival b) g ↔
    ∃ R : Blocks I K, realizes a b R ∧ balances f g R := by
  exact Discordance.Proof.rate_locus a b f g

theorem matches_law {I J H Y I' H' : Type*} [Fintype H] [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype H']
    (a : I → J → ℝ) (K : History I H Y)
    (b : I' → J → ℝ) (L : History I' H' Y) :
    matchesData a K b L ↔ ∀ t, (∀ j, 0 ≤ t j) → dataLaw a K t = dataLaw b L t := by
  exact Discordance.Proof.matches_law a K b L

theorem fits_iff {I J H Y I' H' : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype H']
    (a : I → J → ℝ) (K : History I H Y)
    (b : I' → J → ℝ) (F : Set (History I' H' Y)) (L : History I' H' Y) :
    L ∈ fits a K b F ↔ L ∈ F ∧ valid L ∧
      ∃ R : Blocks I I', realizes a b R ∧ ∀ y, balances (report K y) (report L y) R := by
  exact Discordance.Proof.fits_iff a K b F L

theorem history_interval {I J H Y I' H' : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype H']
    (a : I → J → ℝ) (K : History I H Y)
    (b : I' → J → ℝ) (F : Set (History I' H' Y)) (hc : IsClosed F) (hv : Convex ℝ F)
    (h : (fits a K b F).Nonempty) (D : Finset Y) (g : History I' H' Y)
    (t : J → ℝ) (ht : ∀ j, 0 ≤ t j) (hd : 0 < ∑ y ∈ D, dataLaw a K t y) :
    ∃ l u, l ≤ u ∧ (fun L => attribution b D g L t) '' (fits a K b F) = Set.Icc l u := by
  exact Discordance.Proof.history_interval a K b F hc hv h D g t ht hd

theorem posterior_match {I J H Y I' H' : Type*} [Fintype Y] [Fintype H] [Fintype I] [DecidableEq I] [Fintype J] [Fintype I'] [DecidableEq I'] [Fintype H']
    (a : I → J → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (K : History I H Y) (hk : valid K)
    (b : I' → J → ℝ) (hb : ∀ i j, 0 ≤ b i j) (L : History I' H' Y) (hl : valid L)
    (hm : matchesData a K b L) (D : Finset Y) (g : History I H Y) (g' : History I' H' Y)
    (hg : ∀ B h y, 0 ≤ g B h y ∧ g B h y ≤ 1)
    (hg' : ∀ B h y, 0 ≤ g' B h y ∧ g' B h y ≤ 1) :
    (∀ t, (∀ j, 0 ≤ t j) → (0 < ∑ y ∈ D, dataLaw a K t y) →
      attribution a D g K t = attribution b D g' L t) ↔
    spectrum (survival a) (marked D g K) = spectrum (survival b) (marked D g' L) := by
  exact Discordance.Proof.posterior_match a ha K hk b hb L hl hm D g g' hg hg'

theorem recover_costs {I K J : Type*} [Fintype J] [Fintype I] [Fintype K]
    (a : I → J → ℝ) (b : K → J → ℝ)
    (ha : Function.Injective (integratedCost a)) (hb : Function.Injective (integratedCost b))
    (h₁ : ∀ i j, 0 ≤ a i j) (h₂ : ∀ k j, 0 ≤ b k j)
    (he : Set.range (integratedCost a) = Set.range (integratedCost b))
    :
    ∃ e : I ≃ K, ∀ i, a i = b (e i) := by
  exact Discordance.Proof.recover_costs a b ha hb h₁ h₂ he

theorem visible_identification {I K J Y : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype J] (a : I → J → ℝ) (b : K → J → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ k j, 0 ≤ b k j)
    (f : Y → Finset I → ℝ) (g : Y → Finset K → ℝ)
    (hx : Function.Injective (node (survival a))) (hc : Fintype.card K ≤ Fintype.card I)
    (hv : ∀ S : Finset I, S ≠ ∅ → ∃ z, contrast (f z) S ≠ 0)
    (hm : ∀ z, observation (survival a) (f z) = observation (survival b) (g z)) :
    ∃ e : I ≃ K, (∀ i, a i = b (e i)) ∧ ∀ z B, f z B = g z (B.image e) := by
  exact Discordance.Proof.visible_identification a b ha hb f g hx hc hv hm

theorem cube_contrast {I : Type*} [DecidableEq I] [Fintype I]
    (z : I → ℝ) (f : Finset I → ℝ) (S : Finset I) :
    contrast (cube z f) S = (∏ i ∈ S, (1 - z i)) * exchangeContrast f S := by
  exact Discordance.Proof.cube_contrast z f S

theorem active_iff {I : Type*} [DecidableEq I] [Fintype I]
    (q : Finset I → ℝ) (i : I) :
    active q i ↔ ∃ S, i ∈ S ∧ contrast q S ≠ 0 := by
  exact Discordance.Proof.active_iff q i

theorem edge_survival {I : Type*} [DecidableEq I] [Fintype I]
    (z : I → ℝ) (f : Finset I → ℝ) (i : I) (B : Finset I)
    (h : i ∉ B) (he : cube z f (insert i B) ≠ cube z f B) :
    z i = (probeLaw z f i B - cube z f (insert i B)) /
      (cube z f (insert i B) - cube z f B) := by
  exact Discordance.Proof.edge_survival z f i B h he

theorem adaptive_equivalence {I : Type*} [DecidableEq I] [Fintype I]
    (z w : I → ℝ) (f g : Finset I → ℝ) :
    observation (diagonal z) f = observation (diagonal w) g ↔
    cube z f = cube w g ∧ ∀ i, active (cube z f) i →
      ∃ B, i ∉ B ∧ cube z f (insert i B) ≠ cube z f B ∧
        probeLaw z f i B = probeLaw w g i B := by
  exact Discordance.Proof.adaptive_equivalence z w f g

theorem active_match {I : Type*} [DecidableEq I] [Fintype I]
    (z w : I → ℝ) (f g : Finset I → ℝ) :
    observation (diagonal z) f = observation (diagonal w) g ↔
    cube z f = cube w g ∧ ∀ i, active (cube z f) i → z i = w i := by
  exact Discordance.Proof.active_match z w f g

theorem diagonal_recovery {I : Type*} [DecidableEq I] [Fintype I]
    (z w : I → ℝ) (f g : Finset I → ℝ)
    (hz : ∀ i, z i ≠ 1) (hw : ∀ i, w i ≠ 1)
    (h : observation (diagonal z) f = observation (diagonal w) g) :
    f = g ∧ ∀ i, active (cube z f) i → z i = w i := by
  exact Discordance.Proof.diagonal_recovery z w f g hz hw h

theorem confidence_stability {Θ Z : Type*} [TopologicalSpace Θ] [MetricSpace Z]
    (K : Set Θ) (hk : IsCompact K) (P : Θ → Z) (hp : ContinuousOn P K)
    (p : Z) (U : Set Θ) (hu : IsOpen U) (h : {x ∈ K | P x = p} ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z r, dist p z ≤ r → r ≤ δ →
      {x ∈ K | P x = p} ⊆ {x ∈ K | dist (P x) z ≤ r} ∧
      {x ∈ K | dist (P x) z ≤ r} ⊆ U := by
  exact Discordance.Proof.confidence_stability K hk P hp p U hu h

theorem triplet_continuity {I : Type*} (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (K : Set (Fin 5 → ℝ)) (hk : ∀ x ∈ K, 0 < x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2) :
    ContinuousOn (fun x : Fin 5 → ℝ => fun i => tripletCurve (x 0) (x 1) (x 2) (x 3) (x 4) (s i))
      K := by
  exact Discordance.Proof.triplet_continuity s hs K hk

end Discordance
