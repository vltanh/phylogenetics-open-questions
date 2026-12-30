module
public import BipartitionCover.Main
@[expose] public section
namespace BipartitionCoverChallenge
open BipartitionCover
open scoped BigOperators

/-- Lemma 1. -/
theorem clade_floor_minimum {n a : ℕ} (hn : 4 ≤ n) (ha : 1 ≤ a) (han : a < n) :
    universalFloor n ≤ cladeFloor n a := by
  exact BipartitionCover.clade_floor_minimum hn ha han

/-- Lemma 1 even formula. -/
theorem universal_floor_even (m : ℕ) (hm : 2 ≤ m) :
    universalFloor (2*m) = 4 / (((m:ℝ)+2)*((2*m).choose m:ℝ)) := by
  exact BipartitionCover.universal_floor_even m hm

/-- Lemma 1 odd formula. -/
theorem universal_floor_odd (m : ℕ) (hm : 2 ≤ m) :
    universalFloor (2*m+1) = 2 / (((m:ℝ)+2)*((2*m).choose m:ℝ)) := by
  exact BipartitionCover.universal_floor_odd m hm

/-- Section 4 sharper central confidence bound. -/
theorem central_split_upper (m : ℕ) (hm : 2 ≤ m) :
    2*starSplit (2*m) m ≤ windowUpper m := by
  exact BipartitionCover.central_split_upper m hm

/-- Lemma 4 binomial induction. -/
theorem central_binomial_window (m s : ℕ) (hm : 0 < m) (hs : s ≤ m) :
    (1-2*(s:ℝ)^2/m)*((2*m).choose m:ℝ) ≤ ((2*m).choose (m+s):ℝ) := by
  exact BipartitionCover.central_binomial_window m s hm hs

/-- Lemma 4 binomial ratio. -/
theorem central_seven_eighths (m s : ℕ) (hm : 0 < m) (hs : s ≤ m)
    (hsmall : 16*s*s ≤ m) :
    (7/8:ℝ)*((2*m).choose m:ℝ) ≤ ((2*m).choose (m+s):ℝ) := by
  exact BipartitionCover.central_seven_eighths m s hm hs hsmall

/-- Lemma 4 star marginals. -/
theorem star_split_window (m s : ℕ) (hm : 4096 ≤ m) (hsmall : 16*s*s ≤ m) :
    starSplit (2*m) (m+s) ≤ windowUpper m := by
  exact BipartitionCover.star_split_window m s hm hsmall

/-- Lemma 3 compatible-set uniqueness. -/
theorem large_compatible_unique {α : Type*} [DecidableEq α]
    {U A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ U)
    (heq : A.card = B.card) (hlarge : U.card < 2*A.card)
    (hcomp : NestedOrDisjoint A B) : A = B := by
  exact BipartitionCover.large_compatible_unique hA hB heq hlarge hcomp

/-- Lemma 3 tree-side compatibility. -/
theorem same_side_laminar {α : Type*} [DecidableEq α]
    {U V A B : Finset α} (hA : A ⊆ V) (hB : B ⊆ V) (hV : V ⊂ U)
    (hcomp : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = U) :
    NestedOrDisjoint A B := by
  exact BipartitionCover.same_side_laminar hA hB hV hcomp

/-- Lemma 3 collision mass. -/
theorem exchangeable_collision_bound {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (μ : FiniteLaw Ω) (E : Ω → Prop) (F : Ω → Finset (Finset α))
    (B A₀ : Finset α) (k : ℕ)
    (hA₀ : A₀ ∈ B.powersetCard k) (hlarge : B.card < 2*k)
    (hcomp : ∀ x, E x → ∀ A ∈ F x, ∀ C ∈ F x,
      A ⊆ B → C ⊆ B → NestedOrDisjoint A C)
    (hequal : ∀ A ∈ B.powersetCard k,
      collisionMass μ E F A = collisionMass μ E F A₀) :
    (B.card.choose k:ℝ) * collisionMass μ E F A₀ ≤ eventMass μ E := by
  exact BipartitionCover.exchangeable_collision_bound μ E F B A₀ k hA₀ hlarge hcomp hequal

/-- Theorem 5 first moment. -/
theorem first_moment_formula {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    firstMoment μ hits k = ∑ i, (missingMass μ hits i)^k := by
  exact BipartitionCover.first_moment_formula μ hits k

/-- Theorem 5 second moment. -/
theorem second_moment_formula {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    secondMoment μ hits k = ∑ i, ∑ j, (jointMissingMass μ hits i j)^k := by
  exact BipartitionCover.second_moment_formula μ hits k

/-- Theorem 2 union bound. -/
theorem cover_union_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) :
    failure μ hits k ≤ ∑ i, (missingMass μ hits i)^k := by
  exact BipartitionCover.cover_union_bound μ hits k

/-- Theorem 2 uniform bound. -/
theorem cover_uniform_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (ρ : ℝ) (hρ : 0 ≤ 1-ρ)
    (hfloor : ∀ i, missingMass μ hits i ≤ 1-ρ) :
    failure μ hits k ≤ (Fintype.card I:ℝ) * (1-ρ)^k := by
  exact BipartitionCover.cover_uniform_bound μ hits k ρ hρ hfloor

/-- Theorem 5 Cauchy--Schwarz. -/
theorem positive_functional_second_moment {X : Type*} (F : PositiveFunctional X)
    (Y : X → ℝ) (hY : ∀ x, 0 ≤ Y x)
    (hsecond : 0 < F.apply (fun x => Y x ^ 2)) :
    (F.apply Y)^2 ≤
      F.apply (fun x => if Y x = 0 then 0 else 1) * F.apply (fun x => Y x ^ 2) := by
  exact BipartitionCover.positive_functional_second_moment F Y hY hsecond

/-- Theorem 5 exact iid Cauchy--Schwarz. -/
theorem iid_second_moment_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (hsecond : 0 < secondMoment μ hits k) :
    (firstMoment μ hits k)^2 ≤ failure μ hits k * secondMoment μ hits k := by
  exact BipartitionCover.iid_second_moment_bound μ hits k hsecond

/-- Theorem 5 finite obstruction. -/
theorem finite_cover_obstruction {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (u m : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2) (hm : 0 < m)
    (hmarg : ∀ i, 1-u ≤ missingMass μ hits i ∧ missingMass μ hits i ≤ 1)
    (hjoint : ∀ i j, i ≠ j →
      1-missingMass μ hits i-missingMass μ hits j+jointMissingMass μ hits i j ≤ 2*u/m)
    (hfirst : 4 ≤ (Fintype.card I:ℝ)*(1-u)^k)
    (hfactor : (1+8*u/m)^k ≤ 5/4) :
    2/3 ≤ failure μ hits k := by
  exact BipartitionCover.finite_cover_obstruction μ hits k u m hu0 hu hm hmarg hjoint hfirst hfactor

/-- Theorem 5 logarithmic regime. -/
theorem logarithmic_obstruction_conditions (k : ℕ) {L u m : ℝ}
    (hL : 16 ≤ L) (hu0 : 0 ≤ u) (hu : u ≤ 1/2) (hm : 0 < m)
    (hk : (k:ℝ)*u ≤ Real.log L/4) (hLm : Real.log L ≤ m/16) :
    4 ≤ L*(1-u)^k ∧ (1+8*u/m)^k ≤ 5/4 := by
  exact BipartitionCover.logarithmic_obstruction_conditions k hL hu0 hu hm hk hLm

/-- Theorem 2 exponential bound. -/
theorem cover_exponential_bound {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ 1-ρ) (hfloor : ∀ i, missingMass μ hits i ≤ 1-ρ) :
    failure μ hits k ≤ (Fintype.card I:ℝ)*Real.exp (-(k:ℝ)*ρ) := by
  exact BipartitionCover.cover_exponential_bound μ hits k ρ hρ hfloor

/-- Section 4 confidence obstruction. -/
theorem confidence_obstruction (k : ℕ) {q u δ : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1/2) (hu : 2*q ≤ u)
    (hδ : 0 < δ) (hprob : (1-q)^k ≤ δ) :
    Real.log (1/δ) ≤ (k:ℝ)*u := by
  exact BipartitionCover.confidence_obstruction k hq0 hq hu hδ hprob

/-- Lemma 6 finite coupled-law event bound. -/
theorem coupled_event_bound {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (E F D : Ω → Prop) (hagree : ∀ x, ¬D x → (E x ↔ F x)) :
    |eventMass μ E-eventMass μ F| ≤ eventMass μ D := by
  exact BipartitionCover.coupled_event_bound μ E F D hagree

/-- Lemma 6 dependent edge/locus union. -/
theorem finite_event_union_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : FiniteLaw Ω) (bad : J → Ω → Prop) :
    eventMass μ (fun x => ∃ j, bad j x) ≤ ∑ j, eventMass μ (bad j) := by
  exact BipartitionCover.finite_event_union_bound μ bad

/-- Lemma 6 coupling-error bound. -/
theorem coupled_union_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : FiniteLaw Ω) (E F : Ω → Prop) (bad : J → Ω → Prop)
    (β : ℝ) (hbad : ∀ j, eventMass μ (bad j) ≤ β)
    (hagree : ∀ x, (∀ j, ¬bad j x) → (E x ↔ F x)) :
    |eventMass μ E-eventMass μ F| ≤ (Fintype.card J:ℝ)*β := by
  exact BipartitionCover.coupled_union_bound μ E F bad β hbad hagree

/-- Section 4 positive branch transfer. -/
theorem positive_branch_transfer (k : ℕ) {H F₀ Fε : ℝ}
    (hH : 0 < H) (hstar : 2/3 ≤ F₀)
    (hgap : |Fε-F₀| ≤ (k:ℝ)*H*(1/(6*H*((k:ℝ)+1)))) :
    1/2 < Fε := by
  exact BipartitionCover.positive_branch_transfer k hH hstar hgap

/-- Section 4 combined lower bound. -/
theorem combine_obstructions {k scale a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ scale)
    (h₁ : scale*a/256 ≤ k) (h₂ : scale*b/16 ≤ k) :
    scale*(a+b)/512 ≤ k := by
  exact BipartitionCover.combine_obstructions ha hb hs h₁ h₂

/-- Lemma 4 integer window. -/
theorem integer_window_parameters (m : ℕ) (hm : 4096 ≤ m) :
    let r := Nat.sqrt m / 4
    16 ≤ r+1 ∧ 16*r*r ≤ m ∧ 16*r ≤ m ∧ m ≤ (r+1)^4 := by
  exact BipartitionCover.integer_window_parameters m hm

/-- Lemma 4 collision denominator. -/
theorem interior_binomial_lower (n d : ℕ) (hd : 1 ≤ d) (hdn : d < n) :
    n ≤ n.choose d := by
  exact BipartitionCover.interior_binomial_lower n d hd hdn

/-- Lemma 4 pair bound. -/
theorem collision_to_window_bound {p r u m C : ℝ}
    (hm : 0 < m) (hr : 0 ≤ r) (hC : m/2 ≤ C) (hp : p ≤ u)
    (hcollision : C*r ≤ p) : r ≤ 2*u/m := by
  exact BipartitionCover.collision_to_window_bound hm hr hC hp hcollision

/-- Section 4 logarithmic window size. -/
theorem logarithmic_window_size {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hpow : m ≤ L^4) :
    Real.log m/4 ≤ Real.log L := by
  exact BipartitionCover.logarithmic_window_size hm hL hpow

/-- Theorem 5 applied to the star marginal/collision inputs. -/
theorem central_window_obstruction {Ω : Type*} [Fintype Ω]
    (m : ℕ) (hm : 4096 ≤ m)
    (μ : FiniteLaw Ω) (hits : Ω → Finset (Fin (Nat.sqrt m/4+1)))
    (k : ℕ)
    (hmarg : ∀ i, missingMass μ hits i = 1-starSplit (2*m) (m+i.val))
    (hvalid : ∀ i, missingMass μ hits i ≤ 1)
    (hpair : ∀ i j, i ≠ j →
      1-missingMass μ hits i-missingMass μ hits j+jointMissingMass μ hits i j ≤
        2*windowUpper m/(m:ℝ))
    (hk : (k:ℝ)*windowUpper m ≤ Real.log (Nat.sqrt m/4+1:ℕ)/4) :
    2/3 ≤ failure μ hits k := by
  exact BipartitionCover.central_window_obstruction m hm μ hits k hmarg hvalid hpair hk

/-- Theorem 7 wrong-pair split incompatibility. -/
theorem crossing_cherry_pairs {α : Type*} [DecidableEq α]
    (U : Finset α) (a b c d : α) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) (hd : d ∈ U) :
    ¬CompatibleSplitSides U {a,b} {a,c} := by
  exact BipartitionCover.crossing_cherry_pairs U a b c d hab hac hbc hda hdb hdc hd

/-- Theorem 7 exact independent-locus row. -/
theorem coin_row_survival (q c : ℝ) (k : ℕ) :
    coinRun q k (fun xs => if false ∈ xs then c else 0) = (1-q^k)*c := by
  exact BipartitionCover.coin_row_survival q c k

/-- Theorem 7 exact independent-block product. -/
theorem independent_blocker_failure (q : ℝ) (k M : ℕ) :
    1-blockerSurvival q k M = 1-(1-q^k)^M := by
  exact BipartitionCover.independent_blocker_failure q k M

/-- Theorem 7 exact logarithmic inversion. -/
theorem blocker_logarithmic_obstruction (k M : ℕ) {q δ : ℝ}
    (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfailure : 1-(1-q^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*(-Real.log q) := by
  exact BipartitionCover.blocker_logarithmic_obstruction k M hM hq0 hq1 hδ0 hδ1 hfailure

/-- Theorem 7 lower probability floor. -/
theorem blocker_exponential_scale (k M : ℕ) {q δ d : ℝ}
    (hM : 0 < M) (hq0 : 0 < q) (hq1 : q < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hfloor : Real.exp (-d) ≤ q)
    (hfailure : 1-(1-q^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*d := by
  exact BipartitionCover.blocker_exponential_scale k M hM hq0 hq1 hδ0 hδ1 hfloor hfailure

/-- Theorem 7 finite protected-stem probability. -/
theorem triple_blocker_bounds {f h : ℝ} (hf : 0 < f)
    (hh : Real.log 2 ≤ 3*h) :
    Real.exp (-(f+Real.log 3)) ≤ tripleBlocker f h ∧
      0 < tripleBlocker f h ∧ tripleBlocker f h < 1 := by
  exact BipartitionCover.triple_blocker_bounds hf hh

/-- Theorem 7 explicit finite-tree sample obstruction. -/
theorem finite_triple_obstruction (k M : ℕ) {f h δ : ℝ}
    (hM : 0 < M) (hf : 0 < f) (hh : Real.log 2 ≤ 3*h)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hfailure : 1-(1-(tripleBlocker f h)^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*(f+Real.log 3) := by
  exact BipartitionCover.finite_triple_obstruction k M hM hf hh hδ0 hδ1 hfailure

/-- Corollary 8 prescribed positive-length transfer. -/
theorem fixed_length_transfer (k : ℕ) {H f F₀ Ff : ℝ}
    (hstar : 2/3 ≤ F₀) (hgap : |Ff-F₀| ≤ (k:ℝ)*H*f)
    (hsmall : (k:ℝ)*H*f ≤ 1/6) : 1/2 ≤ Ff := by
  exact BipartitionCover.fixed_length_transfer k hstar hgap hsmall

/-- Corollary 8 perturbed confidence obstruction. -/
theorem perturbed_confidence_obstruction (k : ℕ) {p q β δ : ℝ}
    (hp0 : 0 ≤ p) (hperturb : p ≤ q+β) (hsmall : q+β ≤ 1/2)
    (hδ : 0 < δ) (hprob : (1-p)^k ≤ δ) :
    Real.log (1/δ) ≤ (k:ℝ)*(2*q+2*β) := by
  exact BipartitionCover.perturbed_confidence_obstruction k hp0 hperturb hsmall hδ hprob


open Set
theorem finite_stem_limit (k M : ℕ) {f δ : ℝ}
    (hall : ∀ h : ℝ, f ≤ h → 1 - (1 - (tripleBlocker f h)^k)^M ≤ δ) :
    1 - (1 - ((2/3:ℝ) * Real.exp (-f))^k)^M ≤ δ := by
  exact BipartitionCover.finite_stem_limit k M hall

theorem uniform_stem_obstruction (k M : ℕ) {f δ : ℝ}
    (hM : 0 < M) (hf : 0 < f) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hall : ∀ h : ℝ, f ≤ h → 1 - (1 - (tripleBlocker f h)^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*(f+Real.log (3/2)) := by
  exact BipartitionCover.uniform_stem_obstruction k M hM hf hδ0 hδ1 hall

theorem absorption_eigenfunction (j : ℕ) :
    (j:ℝ) * (j+1) / 2 *
      (3 * (↑(j-1) : ℝ) / (↑(j-1) + 2) - 3 * (j:ℝ) / (j+2)) =
      -(3 * (j:ℝ) / (j+2)) := by
  exact BipartitionCover.absorption_eigenfunction j

theorem finite_absorption_tail (m : ℕ) {f : ℝ} (hf : 0 < f)
    (p : ℝ → ℕ → ℝ)
    (hn : ∀ j ∈ Finset.range m, 0 ≤ p f j)
    (ht : ∑ j ∈ Finset.range m, p 0 j = 1)
    (hp : ∀ j ∈ Finset.range m, 0 ≤ p 0 j)
    (hc : ∀ g : ℕ → ℝ, ContinuousOn
      (fun t => ∑ j ∈ Finset.range m, p t j * g j) (Icc 0 f))
    (hgen : ∀ (g : ℕ → ℝ) (t : ℝ), t ∈ Ioo 0 f →
      HasDerivAt (fun u => ∑ j ∈ Finset.range m, p u j * g j)
        (∑ j ∈ Finset.range m, p t j * ((j:ℝ) * (j+1) / 2 * (g (j-1) - g j))) t) :
    (∑ j ∈ Finset.range m, if j = 0 then 0 else p f j) ≤ 3 * Real.exp (-f) := by
  exact BipartitionCover.finite_absorption_tail m hf p hn ht hp hc hgen

theorem long_branch_cap (k : ℕ) {s f δ F : ℝ}
    (hs : 0 < s) (hδ : 0 < δ)
    (hbound : F ≤ s * (3 * Real.exp (-f))^k)
    (hk : Real.log (s/δ) ≤ (k:ℝ) * (f - Real.log 3)) : F ≤ δ := by
  exact BipartitionCover.long_branch_cap k hs hδ hbound hk

theorem exact_stem_obstruction (k M : ℕ) {f δ : ℝ}
    (hM : 0 < M) (hf : 0 < f) (hδ1 : δ < 1)
    (hall : ∀ h : ℝ, f ≤ h → 1 - (1 - (tripleBlocker f h)^k)^M ≤ δ) :
    ((2/3:ℝ)*Real.exp (-f))^k ≤ 1 - (1-δ)^((M:ℝ)⁻¹) := by
  exact BipartitionCover.exact_stem_obstruction k M hM hf hδ1 hall

end BipartitionCoverChallenge
