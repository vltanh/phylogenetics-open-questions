import InfinitePrefix.Main

noncomputable section
attribute [local instance] Classical.propDecidable

namespace InfinitePrefixChallenge
open InfinitePrefix InfinitePrefix.Law

theorem inverse_nat_pow_chord (x : ℝ) (r : ℕ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    (x ^ r)⁻¹ ≤ (2-x) + (x-1)*((2:ℝ)^r)⁻¹ := by
  exact InfinitePrefix.inverse_nat_pow_chord x r hx1 hx2

theorem step_inverse_moment (p s : ℝ) (r : ℕ) (w : Word)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : 0 < w.length) :
    expect (step p s w) (fun v => invPow r v.length) ≤
      contraction p r * invPow r w.length := by
  exact InfinitePrefix.step_inverse_moment p s r w hp0 hp1 hs0 hs1 hw

theorem clade_inverse_moment (p s : ℝ) (r h : ℕ) (w : Word)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : 0 < w.length) :
    expect (clade p s h w) (cladePotential h r) ≤
      (2*contraction p r)^h * invPow r w.length := by
  exact InfinitePrefix.clade_inverse_moment p s r h w hp0 hp1 hs0 hs1 hw

theorem four_bad_bound (p s : ℝ) (h k r : ℕ) (b : Bool)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    expect (fourClades p s h [b] [b] [b] [b])
      (fun a => if Good h k a then 0 else 1) ≤
      4*(k:ℝ)^r*(2*contraction p r)^h := by
  exact InfinitePrefix.four_bad_bound p s h k r b hp0 hp1 hs0 hs1

theorem family_domination (p s : ℝ) (h : ℕ) (twist b : Bool) (f : QuadData → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ a, 0 ≤ f a) :
    overlap p s * expect (fourClades p s h [b] [b] [b] [b]) f ≤
      expect (family p s h twist b) f := by
  exact InfinitePrefix.family_domination p s h twist b f hp0 hp1 hs0 hs1 hf

theorem prefix_absorbs_tail (h k : ℕ) (a b : QuadData) (ha : Good h k a) :
    observe h k (catData a b) = observe h k a := by
  exact InfinitePrefix.prefix_absorbs_tail h k a b ha

theorem observed_domination (p s : ℝ) (h k : ℕ) (twist : Bool) (f : Observation → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ x, 0 ≤ f x) :
    overlap p s * commonRestricted p s h (k+1) f ≤
      expect (rootLaw p s h twist (k+1)) (fun a => f (observe h (k+1) a)) := by
  exact InfinitePrefix.observed_domination p s h k twist f hp0 hp1 hs0 hs1 hf

theorem common_mass_lower (p s : ℝ) (h k r : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1-4*(k:ℝ)^r*(2*contraction p r)^h ≤ commonRestricted p s h k (fun _ => 1) := by
  exact InfinitePrefix.common_mass_lower p s h k r hp0 hp1 hs0 hs1

theorem prefix_testing_bound (p s : ℝ) (h k r : ℕ) (decision : Observation → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hdec0 : ∀ x, 0 ≤ decision x) (hdec1 : ∀ x, decision x ≤ 1) :
    overlap p s / 2 * (1-4*((k+1:ℕ):ℝ)^r*(2*contraction p r)^h) ≤
      max (risk p s h (k+1) false decision) (risk p s h (k+1) true decision) := by
  exact InfinitePrefix.prefix_testing_bound p s h k r decision hp0 hp1 hs0 hs1 hdec0 hdec1

theorem step_append_expect (p s : ℝ) (u v : Word) (f : Word → ℝ) :
    expect (step p s (u++v)) f =
      expect (step p s u) (fun a => expect (step p s v) (fun b => f (a++b))) := by
  exact InfinitePrefix.step_append_expect p s u v f

theorem independent_channel_interchange (d : Law Word) (e : Law Word)
    (f : Word → Word → ℝ) :
    expect d (fun a => expect e (f a)) = expect e (fun b => expect d (fun a => f a b)) := by
  exact InfinitePrefix.independent_channel_interchange d e f

theorem family_good (p s : ℝ) (h : ℕ) (twist b : Bool) :
    Holds (family p s h twist b) (Good h 1) := by
  exact InfinitePrefix.family_good p s h twist b

theorem rootLaw_good (p s : ℝ) (h k : ℕ) (twist : Bool) :
    Holds (rootLaw p s h twist k) (Good h k) := by
  exact InfinitePrefix.rootLaw_good p s h k twist

theorem rootLaw_add_expect (p s : ℝ) (h k l : ℕ) (twist : Bool) (f : QuadData → ℝ) :
    expect (rootLaw p s h twist (k+l)) f =
      expect (rootLaw p s h twist k) (fun a =>
        expect (rootLaw p s h twist l) (fun b => f (catData a b))) := by
  exact InfinitePrefix.rootLaw_add_expect p s h k l twist f

theorem prefix_projective_consistency (p s : ℝ) (h k l : ℕ) (twist : Bool)
    (f : Observation → ℝ) :
    expect (rootLaw p s h twist (k+l)) (fun a => f (observe h k a)) =
      expect (rootLaw p s h twist k) (fun a => f (observe h k a)) := by
  exact InfinitePrefix.prefix_projective_consistency p s h k l twist f

theorem necessary_prefix_budget (p s : ℝ) (h k r : ℕ) (decision : Observation → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hdec0 : ∀ x, 0 ≤ decision x) (hdec1 : ∀ x, decision x ≤ 1)
    (hsmall : max (risk p s h (k+1) false decision) (risk p s h (k+1) true decision) ≤
      overlap p s / 4) :
    1 ≤ 8*((k+1:ℕ):ℝ)^r*(2*contraction p r)^h := by
  exact InfinitePrefix.necessary_prefix_budget p s h k r decision hp0 hp1 hs0 hs1 hdec0 hdec1 hsmall

theorem illustrative_contraction : contraction (3/4 : ℝ) 4 = 19/64 := by
  exact InfinitePrefix.illustrative_contraction

theorem illustrative_overlap : overlap (3/4 : ℝ) (1/64) = (63/256 : ℝ)^6 := by
  exact InfinitePrefix.illustrative_overlap

theorem illustrative_ks :
    (1+(3/4 : ℝ)) / (1-2*(1/64 : ℝ))^2 = 1792/961 ∧
    (1792/961 : ℝ) < 2 := by
  exact InfinitePrefix.illustrative_ks

theorem near_parameter_bounds (r : ℕ) :
    0 ≤ nearInsertion r ∧ nearInsertion r < 1 ∧
      0 < nearSubstitution r ∧ nearSubstitution r < 1 := by
  exact InfinitePrefix.near_parameter_bounds r

theorem near_contraction (r : ℕ) :
    contraction (nearInsertion r) r = 2*nearDelta r-(nearDelta r)^2 := by
  exact InfinitePrefix.near_contraction r

theorem near_below_ks (r : ℕ) :
    (1+nearInsertion r)/(1-2*nearSubstitution r)^2 < 2 := by
  exact InfinitePrefix.near_below_ks r

theorem near_overlap_formula (r : ℕ) :
    overlap (nearInsertion r) (nearSubstitution r) =
      (nearDelta r*(1-nearDelta r/16))^6 := by
  exact InfinitePrefix.near_overlap_formula r

theorem near_linear_prefix_bound (r h k : ℕ) (decision : Observation → ℝ)
    (hdec0 : ∀ x, 0 ≤ decision x) (hdec1 : ∀ x, decision x ≤ 1) :
    overlap (nearInsertion r) (nearSubstitution r)/2 *
        (1-4*((k+1:ℕ):ℝ)^r*(4*nearDelta r)^h) ≤
      max (risk (nearInsertion r) (nearSubstitution r) h (k+1) false decision)
          (risk (nearInsertion r) (nearSubstitution r) h (k+1) true decision) := by
  exact InfinitePrefix.near_linear_prefix_bound r h k decision hdec0 hdec1

theorem near_linear_exponent_choice (γ : ℝ) (hγ : γ < 1) :
    ∃ r : ℕ, 3 ≤ r ∧ 2 < (r : ℝ)*(1-γ) := by
  exact InfinitePrefix.near_linear_exponent_choice γ hγ

end InfinitePrefixChallenge
