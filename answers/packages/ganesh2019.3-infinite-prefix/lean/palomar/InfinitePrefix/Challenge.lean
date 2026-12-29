import Mathlib

noncomputable section
attribute [local instance] Classical.propDecidable

-- BEGIN SHARED DEFINITIONS
namespace InfinitePrefix

inductive Law (α : Type) where
  | atom : α → Law α
  | coin : ℝ → Law α → Law α → Law α

namespace Law

variable {α β γ : Type}

def expect : Law α → (α → ℝ) → ℝ
  | .atom x, f => f x
  | .coin p a b, f => (1-p) * expect a f + p * expect b f

def Valid : Law α → Prop
  | .atom _ => True
  | .coin p a b => 0 ≤ p ∧ p ≤ 1 ∧ Valid a ∧ Valid b

def Holds : Law α → (α → Prop) → Prop
  | .atom x, P => P x
  | .coin _ a b, P => Holds a P ∧ Holds b P

def bind : Law α → (α → Law β) → Law β
  | .atom x, k => k x
  | .coin p a b, k => .coin p (bind a k) (bind b k)

def map (f : α → β) (d : Law α) : Law β := bind d (fun x => .atom (f x))

def prob (d : Law α) (P : α → Prop) [DecidablePred P] : ℝ :=
  expect d (fun x => if P x then 1 else 0)

def Selects (d : Law α) (q : ℝ) (x : α) : Prop :=
  ∀ f : α → ℝ, (∀ y, 0 ≤ f y) → q*f x ≤ expect d f

end Law

open Law

abbrev Word := List Bool

def site (p s : ℝ) (b : Bool) : Law Word :=
  .coin s
    (.coin p (.atom [b]) (.coin (1/2) (.atom [b,false]) (.atom [b,true])))
    (.coin p (.atom [!b]) (.coin (1/2) (.atom [!b,false]) (.atom [!b,true])))

def step (p s : ℝ) : Word → Law Word
  | [] => .atom []
  | b :: bs => bind (site p s b) (fun u => map (fun v => u ++ v) (step p s bs))

def invPow (r : ℕ) (m : ℕ) : ℝ := ((m:ℝ)^r)⁻¹

def contraction (p : ℝ) (r : ℕ) : ℝ := 1-p+p*((2:ℝ)^r)⁻¹

abbrev CladeData := ℕ → Word

abbrev QuadData := Fin 4 → CladeData

def joinData (h : ℕ) (a b : CladeData) : CladeData :=
  fun i => if i < 2^h then a i else b (i-2^h)

def clade (p s : ℝ) : ℕ → Word → Law CladeData
  | 0, w => .atom (fun _ => w)
  | h+1, w => bind (step p s w) fun u => bind (clade p s h u) fun a =>
      bind (step p s w) fun v => map (joinData h a) (clade p s h v)

def cladePotential (h r : ℕ) (a : CladeData) : ℝ :=
  ∑ i ∈ Finset.range (2^h), invPow r (a i).length

def fourClades (p s : ℝ) (h : ℕ) (u v w x : Word) : Law QuadData :=
  bind (clade p s h u) fun a => bind (clade p s h v) fun b =>
    bind (clade p s h w) fun c => map (fun d => ![a,b,c,d]) (clade p s h x)

def quadPotential (h r : ℕ) (a : QuadData) : ℝ :=
  cladePotential h r (a 0) + cladePotential h r (a 1) +
    cladePotential h r (a 2) + cladePotential h r (a 3)

def Good (h k : ℕ) (a : QuadData) : Prop :=
  ∀ j (i : ℕ), i < 2^h → k ≤ (a j i).length

def route (p s : ℝ) (h : ℕ) (twist : Bool) (a b c d : Word) : Law QuadData :=
  if twist then fourClades p s h a c b d else fourClades p s h a b c d

def family (p s : ℝ) (h : ℕ) (twist b : Bool) : Law QuadData :=
  bind (step p s [b]) fun u => bind (step p s [b]) fun v =>
    bind (step p s u) fun a => bind (step p s u) fun c =>
      bind (step p s v) fun d => bind (step p s v) fun e => route p s h twist a c d e

def quiet (p s : ℝ) : ℝ := (1-s)*(1-p)

def overlap (p s : ℝ) : ℝ := (quiet p s)^6

abbrev Observation := Fin 4 → List Word

def observe (h k : ℕ) (a : QuadData) : Observation :=
  fun j => (List.range (2^h)).map (fun i => (a j i).take k)

def catData (a b : QuadData) : QuadData := fun j i => a j i ++ b j i

def emptyData : QuadData := fun _ _ => []

def rootLaw (p s : ℝ) (h : ℕ) (twist : Bool) : ℕ → Law QuadData
  | 0 => .atom emptyData
  | k+1 => .coin (1 / ((2 : ℕ) : ℝ))
      (bind (family p s h twist false) fun a => map (catData a) (rootLaw p s h twist k))
      (bind (family p s h twist true) fun a => map (catData a) (rootLaw p s h twist k))

def common (p s : ℝ) (h : ℕ) : Law QuadData :=
  .coin (1 / ((2 : ℕ) : ℝ)) (fourClades p s h [false] [false] [false] [false])
    (fourClades p s h [true] [true] [true] [true])

def commonRestricted (p s : ℝ) (h k : ℕ) (f : Observation → ℝ) : ℝ :=
  expect (common p s h) (fun a => if Good h k a then f (observe h k a) else 0)

def risk (p s : ℝ) (h k : ℕ) (twist : Bool) (decision : Observation → ℝ) : ℝ :=
  expect (rootLaw p s h twist k) (fun a =>
    if twist then 1-decision (observe h k a) else decision (observe h k a))

def nearDelta (r : ℕ) : ℝ := (((2 : ℕ) : ℝ)^r)⁻¹

def nearInsertion (r : ℕ) : ℝ := 1-nearDelta r

def nearSubstitution (r : ℕ) : ℝ := nearDelta r/16

end InfinitePrefix
-- END SHARED DEFINITIONS

namespace InfinitePrefixChallenge
open InfinitePrefix InfinitePrefix.Law

theorem inverse_nat_pow_chord (x : ℝ) (r : ℕ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    (x ^ r)⁻¹ ≤ (2-x) + (x-1)*((2:ℝ)^r)⁻¹ := by
  sorry

theorem step_inverse_moment (p s : ℝ) (r : ℕ) (w : Word)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : 0 < w.length) :
    expect (step p s w) (fun v => invPow r v.length) ≤
      contraction p r * invPow r w.length := by
  sorry

theorem clade_inverse_moment (p s : ℝ) (r h : ℕ) (w : Word)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hw : 0 < w.length) :
    expect (clade p s h w) (cladePotential h r) ≤
      (2*contraction p r)^h * invPow r w.length := by
  sorry

theorem four_bad_bound (p s : ℝ) (h k r : ℕ) (b : Bool)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    expect (fourClades p s h [b] [b] [b] [b])
      (fun a => if Good h k a then 0 else 1) ≤
      4*(k:ℝ)^r*(2*contraction p r)^h := by
  sorry

theorem family_domination (p s : ℝ) (h : ℕ) (twist b : Bool) (f : QuadData → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ a, 0 ≤ f a) :
    overlap p s * expect (fourClades p s h [b] [b] [b] [b]) f ≤
      expect (family p s h twist b) f := by
  sorry

theorem prefix_absorbs_tail (h k : ℕ) (a b : QuadData) (ha : Good h k a) :
    observe h k (catData a b) = observe h k a := by
  sorry

theorem observed_domination (p s : ℝ) (h k : ℕ) (twist : Bool) (f : Observation → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ x, 0 ≤ f x) :
    overlap p s * commonRestricted p s h (k+1) f ≤
      expect (rootLaw p s h twist (k+1)) (fun a => f (observe h (k+1) a)) := by
  sorry

theorem common_mass_lower (p s : ℝ) (h k r : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1-4*(k:ℝ)^r*(2*contraction p r)^h ≤ commonRestricted p s h k (fun _ => 1) := by
  sorry

theorem prefix_testing_bound (p s : ℝ) (h k r : ℕ) (decision : Observation → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hdec0 : ∀ x, 0 ≤ decision x) (hdec1 : ∀ x, decision x ≤ 1) :
    overlap p s / 2 * (1-4*((k+1:ℕ):ℝ)^r*(2*contraction p r)^h) ≤
      max (risk p s h (k+1) false decision) (risk p s h (k+1) true decision) := by
  sorry

theorem step_append_expect (p s : ℝ) (u v : Word) (f : Word → ℝ) :
    expect (step p s (u++v)) f =
      expect (step p s u) (fun a => expect (step p s v) (fun b => f (a++b))) := by
  sorry

theorem independent_channel_interchange (d : Law Word) (e : Law Word)
    (f : Word → Word → ℝ) :
    expect d (fun a => expect e (f a)) = expect e (fun b => expect d (fun a => f a b)) := by
  sorry

theorem family_good (p s : ℝ) (h : ℕ) (twist b : Bool) :
    Holds (family p s h twist b) (Good h 1) := by
  sorry

theorem rootLaw_good (p s : ℝ) (h k : ℕ) (twist : Bool) :
    Holds (rootLaw p s h twist k) (Good h k) := by
  sorry

theorem rootLaw_add_expect (p s : ℝ) (h k l : ℕ) (twist : Bool) (f : QuadData → ℝ) :
    expect (rootLaw p s h twist (k+l)) f =
      expect (rootLaw p s h twist k) (fun a =>
        expect (rootLaw p s h twist l) (fun b => f (catData a b))) := by
  sorry

theorem prefix_projective_consistency (p s : ℝ) (h k l : ℕ) (twist : Bool)
    (f : Observation → ℝ) :
    expect (rootLaw p s h twist (k+l)) (fun a => f (observe h k a)) =
      expect (rootLaw p s h twist k) (fun a => f (observe h k a)) := by
  sorry

theorem necessary_prefix_budget (p s : ℝ) (h k r : ℕ) (decision : Observation → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hdec0 : ∀ x, 0 ≤ decision x) (hdec1 : ∀ x, decision x ≤ 1)
    (hsmall : max (risk p s h (k+1) false decision) (risk p s h (k+1) true decision) ≤
      overlap p s / 4) :
    1 ≤ 8*((k+1:ℕ):ℝ)^r*(2*contraction p r)^h := by
  sorry

theorem illustrative_contraction : contraction (3/4 : ℝ) 4 = 19/64 := by
  sorry

theorem illustrative_overlap : overlap (3/4 : ℝ) (1/64) = (63/256 : ℝ)^6 := by
  sorry

theorem illustrative_ks :
    (1+(3/4 : ℝ)) / (1-2*(1/64 : ℝ))^2 = 1792/961 ∧
    (1792/961 : ℝ) < 2 := by
  sorry

theorem near_parameter_bounds (r : ℕ) :
    0 ≤ nearInsertion r ∧ nearInsertion r < 1 ∧
      0 < nearSubstitution r ∧ nearSubstitution r < 1 := by
  sorry

theorem near_contraction (r : ℕ) :
    contraction (nearInsertion r) r = 2*nearDelta r-(nearDelta r)^2 := by
  sorry

theorem near_below_ks (r : ℕ) :
    (1+nearInsertion r)/(1-2*nearSubstitution r)^2 < 2 := by
  sorry

theorem near_overlap_formula (r : ℕ) :
    overlap (nearInsertion r) (nearSubstitution r) =
      (nearDelta r*(1-nearDelta r/16))^6 := by
  sorry

theorem near_linear_prefix_bound (r h k : ℕ) (decision : Observation → ℝ)
    (hdec0 : ∀ x, 0 ≤ decision x) (hdec1 : ∀ x, decision x ≤ 1) :
    overlap (nearInsertion r) (nearSubstitution r)/2 *
        (1-4*((k+1:ℕ):ℝ)^r*(4*nearDelta r)^h) ≤
      max (risk (nearInsertion r) (nearSubstitution r) h (k+1) false decision)
          (risk (nearInsertion r) (nearSubstitution r) h (k+1) true decision) := by
  sorry

theorem near_linear_exponent_choice (γ : ℝ) (hγ : γ < 1) :
    ∃ r : ℕ, 3 ≤ r ∧ 2 < (r : ℝ)*(1-γ) := by
  sorry

end InfinitePrefixChallenge
