module

public import CalibratedDates

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Classical ENNReal NNReal Topology
open CalibratedDates
open Real (exp)

namespace CalibratedDatesChallenge

section

variable {ρ : ℝ} {a : ℕ → ℝ}

theorem mass_one (h : ErrorRate ρ) :
    (∀ k, 0 < weight ρ k) ∧ HasSum (weight ρ) 1 := by
  exact CalibratedDates.mass_one h

end

section

variable {ρ : ℝ} {a : ℕ → ℝ}

theorem tilted_range (h : ErrorRate ρ) (ha : InRange a) : tilted ρ a ∈ Set.Icc 0 1 := by
  exact CalibratedDates.tilted_range h ha

end

section

variable {ρ : ℝ} {a : ℕ → ℝ}

theorem tilted_positive (h : ErrorRate ρ) (ha : InRange a) :
    0 < tilted ρ a ↔ ∃ k, 0 < a k := by
  exact CalibratedDates.tilted_positive h ha

end

section

variable {ρ : ℝ} {a : ℕ → ℝ}

theorem tilted_tail (h : ErrorRate ρ) (ha : InRange a) (m : ℕ) :
    tilted ρ a = partialSum ρ a m + ρ^m * tilted ρ (fun i => a (i+m)) := by
  exact CalibratedDates.tilted_tail h ha m

end

section

variable {ρ : ℝ} {a : ℕ → ℝ}

theorem truncation (h : ErrorRate ρ) (ha : InRange a) (m : ℕ) :
    0 ≤ partialSum ρ a m ∧ tilted ρ a - partialSum ρ a m ∈ Set.Icc 0 (ρ^m) := by
  exact CalibratedDates.truncation h ha m

end

section

variable {ρ : ℝ} {A : Type*} {μ : (A → ℝ) → ℝ} {S : A → A} {f : A → ℝ}

theorem observed_range (h : ErrorRate ρ) (hm : Valid μ) (S : A → A) :
    Valid (observed ρ S μ) := by
  exact CalibratedDates.observed_range h hm S

end

section

variable {ρ : ℝ} {A : Type*} {μ : (A → ℝ) → ℝ} {S : A → A} {f : A → ℝ}

theorem observed_positive (h : ErrorRate ρ) (hm : Valid μ) (hf : InRange f) (S : A → A) :
    0 < observed ρ S μ f ↔ ∃ k : ℕ, 0 < μ (f ∘ S^[k]) := by
  exact CalibratedDates.observed_positive h hm hf S

end

section

variable {ρ : ℝ} {A : Type*} {μ : (A → ℝ) → ℝ} {S : A → A} {f : A → ℝ}

theorem renewal (h : ErrorRate ρ) (hm : Valid μ) (hf : InRange f) (S : A → A) :
    observed ρ S μ f = (1-ρ) * μ f + ρ * observed ρ S μ (f ∘ S) := by
  exact CalibratedDates.renewal h hm hf S

end

section

variable {ρ : ℝ} {A : Type*} {μ : (A → ℝ) → ℝ} {S : A → A} {f : A → ℝ}

theorem correction (h : ErrorRate ρ) (hm : Valid μ) (hf : InRange f) (S : A → A) :
    invert ρ (observed ρ S μ f) (observed ρ S μ (f ∘ S)) = μ f := by
  exact CalibratedDates.correction h hm hf S

end

section

variable {ρ : ℝ} {A : Type*} {μ : (A → ℝ) → ℝ} {S : A → A} {f : A → ℝ}

theorem learn_rate (h : ErrorRate ρ) (hm : Valid μ) (hf : InRange f) (hz : μ f = 0)
    (hv : ∃ k : ℕ, 0 < μ (f ∘ S^[k])) :
    0 < observed ρ S μ (f ∘ S) ∧ observed ρ S μ f / observed ρ S μ (f ∘ S) = ρ := by
  exact CalibratedDates.learn_rate h hm hf hz hv

end

section

variable {ρ : ℝ} {A : Type*} {μ : (A → ℝ) → ℝ} {S : A → A} {f : A → ℝ}

theorem identifiable {σ : ℝ} {ν : (A → ℝ) → ℝ}
    (hr : ErrorRate ρ) (hs : ErrorRate σ) (hm : Valid μ) (hn : Valid ν)
    (hf : InRange f) (hz : μ f = 0) (hz' : ν f = 0) (hv : ∃ k : ℕ, 0 < μ (f ∘ S^[k]))
    (he : ∀ g, InRange g → observed ρ S μ g = observed σ S ν g) :
    ρ = σ ∧ ∀ g, InRange g → μ g = ν g := by
  exact CalibratedDates.identifiable hr hs hm hn hf hz hz' hv he

end

section

variable {V : Type*} {d β ρ : ℝ}

theorem clipped (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) (hb : 0 < β) (k : ℕ) :
    (clip d)^[k] (β*t) = report β d k t := by
  exact CalibratedDates.clipped hd ht hb k

end

section

variable {V : Type*} {d β ρ : ℝ}

theorem downward (hd : 0 < d) {t : ℝ} (ht : 0 < t) (h1 : β < 1)
    (k : ℕ) : 0 ≤ report β d k t ∧ report β d k t < t ∧
      ∃ m, ∀ i ≥ m, report β d i t = 0 := by
  exact CalibratedDates.downward hd ht h1 k

end

section

variable {V : Type*} {d β ρ : ℝ}

theorem preserves_order (d : ℝ) (hb : 0 < β) (k : ℕ) {s t : ℝ} (h : s ≤ t) :
    report β d k s ≤ report β d k t := by
  exact CalibratedDates.preserves_order d hb k h

end

section

variable {V : Type*} {d β ρ : ℝ}

theorem test_shift (hd : 0 < d) (v : V) (k : ℕ) :
    zeroTest v ∘ (dates d)^[k] =
      {x : V → ℝ | x v ≤ k*d}.indicator (1 : (V → ℝ) → ℝ) := by
  exact CalibratedDates.test_shift hd v k

end

section

variable {V : Type*} {d β ρ : ℝ}

theorem valid_probability {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P] :
    Valid (fun f => ∫ a, f a ∂P) := by
  exact CalibratedDates.valid_probability P

end

section

variable {V : Type*} {d β ρ : ℝ}

theorem calibrator (hd : 0 < d) (h : ErrorRate ρ) (v : V)
    (P : Measure (V → ℝ)) [IsProbabilityMeasure P] (hp : P {x | x v ≤ 0} = 0) :
    let ν := observed ρ (dates d) (fun f => ∫ x, f x ∂P)
    0 < ν (zeroTest v) ∧ 0 < ν (zeroTest v ∘ dates d) ∧
      ν (zeroTest v) / ν (zeroTest v ∘ dates d) = ρ := by
  exact CalibratedDates.calibrator hd h v P hp

end

section

variable {S : Type*} [Fintype S] {r : S → ℕ} {d : ℕ}

theorem branch_integral {j : ℕ} (h : j < d) (c t : ℝ) :
    (∫ u in (0:ℝ)..t, exp (-(d:ℝ)*u) * (c * exp (-(j:ℝ)*(t-u)))) =
      c/((d:ℝ)-j) * exp (-(j:ℝ)*t) - c/((d:ℝ)-j) * exp (-(d:ℝ)*t) := by
  exact CalibratedDates.branch_integral h c t

end

section

variable {S : Type*} [Fintype S] {r : S → ℕ} {d : ℕ}

theorem epoch (hr : ∀ x, r x < d) (a : S → ℕ → ℝ) (v t : ℝ) :
    series d (advance d v (collected r a)) t =
      exp (-(d:ℝ)*t)*v +
      ∫ u in (0:ℝ)..t, exp (-(d:ℝ)*u) * ∑ x, series (r x) (a x) (t-u) := by
  exact CalibratedDates.epoch hr a v t

end

section

variable {S : Type*} [Fintype S] {r : S → ℕ} {d : ℕ}
variable {A : Type*} {rate : A → ℕ} {next : A → List A}

theorem compile_correct (h : ∀ x y, y ∈ next x → rate y < rate x)
    (v : A → ℝ) (n : ℕ) (x : A) (t : ℝ) :
    series (rate x) (compileEpoch rate next v n x) t =
      backward rate next v n x t := by
  exact CalibratedDates.compile_correct h v n x t

end

section

variable {S : Type*} [Fintype S] {r : S → ℕ} {d : ℕ}
variable {A : Type*} {rate : A → ℕ} {next : A → List A}

theorem depth (h : ∀ x y, y ∈ next x → rate y < rate x)
    (v : A → ℝ) (n k : ℕ) (x : A) (hx : rate x ≤ n) (t : ℝ) :
    backward rate next v (n+k) x t = backward rate next v n x t := by
  exact CalibratedDates.depth h v n k x hx t

end

section

variable {S : Type*} [Fintype S] {r : S → ℕ} {d : ℕ}
variable {A : Type*} {rate : A → ℕ} {next : A → List A}

theorem merger_rate (a b c : ℕ) (hb : 0 < b) (h : a = b+1) :
    c + b.choose 2 < c + a.choose 2 := by
  exact CalibratedDates.merger_rate a b c hb h

end

section

variable {I C : Type*} [Fintype I] [Fintype C]
variable {ρ π : C → ℝ} {a : C → I → ℕ → ℝ}

theorem likelihood_positive {r : ℝ} {b : I → ℕ → ℝ} (h : ErrorRate r)
    (ha : ∀ i, InRange (b i)) (hv : ∀ i, ∃ k, 0 < b i k) :
    0 < likelihood r b := by
  exact CalibratedDates.likelihood_positive h ha hv

end

section

variable {I C : Type*} [Fintype I] [Fintype C]
variable {ρ π : C → ℝ} {a : C → I → ℕ → ℝ}

theorem likelihood_bounds {r : ℝ} {b : I → ℕ → ℝ} (h : ErrorRate r)
    (ha : ∀ i, InRange (b i)) (m : ℕ) :
    0 ≤ restricted r b m ∧ restricted r b m ≤ likelihood r b ∧ likelihood r b ≤ 1 ∧
    likelihood r b - restricted r b m ≤ Fintype.card I * r^m := by
  exact CalibratedDates.likelihood_bounds h ha m

end

section

variable {I C : Type*} [Fintype I] [Fintype C]
variable {ρ π : C → ℝ} {a : C → I → ℕ → ℝ}

theorem posterior_bound (hπ : ∀ x, 0 ≤ π x) (hr : ∀ x, ErrorRate (ρ x))
    (ha : ∀ x i, InRange (a x i)) (m : ℕ)
    (hz : 0 < ∑ x, finiteJoint π ρ a m x) {F : C → ℝ} (hf : InRange F) :
    |posterior (joint π ρ a) F - posterior (finiteJoint π ρ a m) F| ≤
      remainder I π ρ m / ∑ x, finiteJoint π ρ a m x := by
  exact CalibratedDates.posterior_bound hπ hr ha m hz hf

end

section

variable {I C : Type*} [Fintype I] [Fintype C]
variable {ρ π : C → ℝ} {a : C → I → ℕ → ℝ}

theorem metropolis {u : C → ℝ} {q : C → C → ℝ} (h : ∀ x, 0 < u x) (hq : Proposal q) :
    Proposal (move u q) ∧ (∀ x y, u x * move u q x y = u y * move u q y x) ∧
      ∀ y, ∑ x, u x * move u q x y = u y := by
  exact CalibratedDates.metropolis h hq

end

section

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}

omit [IsProbabilityMeasure P] in
theorem scale_positive (h : Sampling P w Y S f μ ρ) : 0 < scale w := by
  exact CalibratedDates.scale_positive h

end

section

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}

theorem uniform_error [Fintype J] (h : Sampling P w Y S f μ ρ) (r : ℝ) (hr : 0 ≤ r) :
    P.real {z | ¬ Accurate (estimate w Y S f z) (mean ρ S μ f) r} ≤ risk J w r := by
  exact CalibratedDates.uniform_error h r hr

end

section

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}
variable [Fintype J]

theorem calibrate [Nonempty J] (hv : 0 < scale w)
    {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1) :
    risk J w (radius J w α) = α := by
  exact CalibratedDates.calibrate hv hα h1

end

section

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}
variable {M B : J × Bool → ℝ} {r σ : ℝ}

theorem enclosure (h : ErrorRate ρ) (hm : Valid μ) (hf : ∀ j, InRange (f j))
    (z : J) (hz : μ (f z) = 0) (ha : Accurate M (mean ρ S μ f) r) :
    Enclosure M r ρ (ideal μ f) z (mean ρ S μ f (z,true)) := by
  exact CalibratedDates.enclosure h hm hf z hz ha

end

section

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}
variable {M B : J × Bool → ℝ} {r σ : ℝ}

theorem localized {m : J → ℝ} {z : J} {b δ : ℝ} (h : ErrorRate ρ)
    (hb : 0 < b) (h₁ : 4*r < δ*b) (h₂ : 4*r*(1+b) < (1-ρ)*b*δ)
    (he : Enclosure M r ρ m z b) : Localized M r ρ m z δ := by
  exact CalibratedDates.localized h hb h₁ h₂ he

end

section

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}
variable {M B : J × Bool → ℝ} {r σ : ℝ}

theorem finite_sample [Fintype J] (sample : Sampling P w Y S f μ ρ)
    (z : J) (hz : μ (f z) = 0) {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1) :
    P.real {x | ¬ Enclosure (estimate w Y S f x) (radius J w α) ρ (ideal μ f) z
      (mean ρ S μ f (z,true))} ≤ α := by
  exact CalibratedDates.finite_sample sample z hz hα h1

end

section

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}
variable {K : ℕ → Type*} [∀ n, Fintype (K n)] {u : ∀ n, K n → ℝ}

theorem shrinking_risk (J : Type*) [Fintype J]
    (hv : ∀ n, 0 < scale (u n)) (hu : Tendsto (fun n => scale (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => shrinking (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => risk J (u n) (shrinking (u n))) atTop (𝓝 0) := by
  exact CalibratedDates.shrinking_risk J hv hu

end

section

variable {Ω I A J : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {w : I → ℝ} {Y : I → Ω → A} {S : A → A} {f : J → A → ℝ}
variable {μ : (A → ℝ) → ℝ} {ρ : ℝ}
variable {K : ℕ → Type*} [∀ n, Fintype (K n)] {u : ∀ n, K n → ℝ}

theorem consistent [Fintype J] {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
    (ν : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (ν n)]
    (Z : ∀ n, K n → B n → A)
    (sample : ∀ n, Sampling (ν n) (u n) (Z n) S f μ ρ)
    (z : J) (hz : μ (f z) = 0) (hv : ∃ k : ℕ, 0 < μ (f z ∘ S^[k]))
    (hu : Tendsto (fun n => scale (u n)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (ν n).real {x | ¬ Localized (estimate (u n) (Z n) S f x)
      (shrinking (u n)) ρ (ideal μ f) z δ}) atTop (𝓝 0) := by
  exact CalibratedDates.consistent ν Z sample z hz hv hu hd

end

section

variable {p q : Gall} {s : ℕ}

theorem laplace_range (s : ℕ) : InRange (laplace s) := by
  exact CalibratedDates.laplace_range s

end

section

variable {p q : Gall} {s : ℕ}

theorem meet_transform {β t : ℝ} (hb : 0 < β) (ht : 0 ≤ t) (s : ℕ) :
    (1+s*β)*meet β t (laplace s) = stamp β t ^ s := by
  exact CalibratedDates.meet_transform hb ht s

end

section

variable {p q : Gall} {s : ℕ}

theorem before_transform {β τ : ℝ} (hb : 0 < β) (ht : 0 ≤ τ) (s : ℕ) :
    (1+s*β)*before β τ (laplace s) = 1-exp (-τ)*stamp β τ^s := by
  exact CalibratedDates.before_transform hb ht s

end

section

variable {p q : Gall} {s : ℕ}

theorem sister_transform {β r t g : ℝ} (hb : 0 < β) (hr : 0 ≤ r) (ht : 0 ≤ t) (s : ℕ) :
    (1+s*β) * sister β r t g (laplace s) = affineMoment β r t g s := by
  exact CalibratedDates.sister_transform hb hr ht s

end

section

variable {p q : Gall} {s : ℕ}

theorem hybrid_transform {β r τ g : ℝ} (hb : 0 < β) (hr : 0 ≤ r) (ht : 0 ≤ τ) :
    (1+β) * twin β r τ g (laplace 1) = 1-delay β r τ g := by
  exact CalibratedDates.hybrid_transform hb hr ht

end

section

variable {p q : Gall} {s : ℕ}

theorem identify_clock {β γ x y a b : ℝ} (hb : 0 < β) (hg : 0 < γ) (hx : 0 < x)
    (ha : (1+β)*a = x) (ha' : (1+γ)*a = y)
    (hb₁ : (1+2*β)*b = x^2) (hb₂ : (1+2*γ)*b = y^2) :
    β = γ ∧ x = y := by
  exact CalibratedDates.identify_clock hb hg hx ha ha' hb₁ hb₂

end

section

variable {p q : Gall} {s : ℕ}

theorem identify_parent {β r t t' g g' : ℝ} (hb : 0 < β) (ht : t < r)
    (hg : 0 < g) (h₁ : affineMoment β r t g 1 = affineMoment β r t' g' 1)
    (h₂ : affineMoment β r t g 2 = affineMoment β r t' g' 2) :
    t = t' ∧ g = g' := by
  exact CalibratedDates.identify_parent hb ht hg h₁ h₂

end

section

variable {p q : Gall} {s : ℕ}

theorem delay_decreases {β r g u v : ℝ} (hb : 0 < β) (hg : 0 < g) (h1 : g < 1)
    (huv : u < v) (hvr : v < r) : delay β r v g < delay β r u g := by
  exact CalibratedDates.delay_decreases hb hg h1 huv hvr

end

section

variable {p q : Gall} {s : ℕ}

theorem basal_minimal (h : Allowed p) :
    moment p .parents 1 < moment p .first 1 ∧ moment p .parents 1 < moment p .second 1 := by
  exact CalibratedDates.basal_minimal h

end

section

variable {p q : Gall} {s : ℕ}

theorem gall_unique (hp : Allowed p) (hq : Allowed q) (he : agrees p q) : p = q := by
  exact CalibratedDates.gall_unique hp hq he

end

section

variable {p : Gall} {x y : Network} {K : Set Network}

theorem moment_formula (hp : Allowed p) (j : Pair) (s : ℕ) :
    (1+s*p.compression)*moment p j s = signal p j s := by
  exact CalibratedDates.moment_formula hp j s

end

section

variable {p : Gall} {x y : Network} {K : Set Network}

theorem signature_range (h : legal x) : InRange (signature x) := by
  exact CalibratedDates.signature_range h

end

section

variable {p : Gall} {x y : Network} {K : Set Network}

theorem hybrid_label (h : legal x) {i : Fin 3} (hi : i ≠ x.1) :
    signature x (some ((x.1,false),false)) < signature x (some ((i,false),false)) := by
  exact CalibratedDates.hybrid_label h hi

end

section

variable {p : Gall} {x y : Network} {K : Set Network}

theorem network_unique (hx : legal x) (hy : legal y) (he : signature x = signature y) : x = y := by
  exact CalibratedDates.network_unique hx hy he

end

section

variable {p : Gall} {x y : Network} {K : Set Network}

theorem signature_continuous (hK : ∀ x ∈ K, legal x) : ContinuousOn signature K := by
  exact CalibratedDates.signature_continuous hK

end

section

variable {p : Gall} {x y : Network} {K : Set Network}

theorem separated (hk : IsCompact K) (hK : ∀ x ∈ K, legal x)
    (hx : x ∈ K) {U : Set Network} (hu : IsOpen U) (hxu : x ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, (∀ j, |signature y j - signature x j| < ε) → y ∈ U := by
  exact CalibratedDates.separated hk hK hx hu hxu

end

section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

omit [IsProbabilityMeasure P] in
theorem expected_signature (h : Marginals x P) :
    ideal (expectation P) feature = signature x := by
  exact CalibratedDates.expected_signature h

end

section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

omit [IsProbabilityMeasure Q] in
theorem report_sample (h : Reports Q w Y P ρ d) :
    Sampling Q w Y (dates d) feature (expectation P) ρ := by
  exact CalibratedDates.report_sample h

end

section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

theorem identify_network (hx : legal x) (hy : legal y) (hd : 0 < d)
    {R : Measure (PairIndex → ℝ)} [IsProbabilityMeasure R]
    {σ : ℝ} (hr : ErrorRate ρ) (hs : ErrorRate σ)
    (hp : Marginals x P) (hq : Marginals y R)
    (he : mean ρ (dates d) (expectation P) feature = mean σ (dates d) (expectation R) feature) :
    x = y ∧ ρ = σ := by
  exact CalibratedDates.identify_network hx hy hd hr hs hp hq he

end

section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

theorem network_coverage (h : Reports Q w Y P ρ d) (hp : Marginals x P)
    {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1) :
    Q.real {z | ¬ Enclosure (estimate w Y (dates d) feature z) (radius Index w α) ρ
      (signature x) none (mean ρ (dates d) (expectation P) feature (none,true))} ≤ α := by
  exact CalibratedDates.network_coverage h hp hα h1

end

section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

theorem network_consistency (hk : IsCompact K) (hK : ∀ x ∈ K, legal x)
    (hx : x ∈ K) (hu : IsOpen U) (hxu : x ∈ U)
    (hp : Marginals x P)
    {B L : ℕ → Type*} [∀ n, MeasurableSpace (B n)] [∀ n, Fintype (L n)]
    (ν : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (ν n)]
    (Z : ∀ n, L n → B n → PairIndex → ℝ) (u : ∀ n, L n → ℝ)
    (sample : ∀ n, Reports (ν n) (u n) (Z n) P ρ d)
    (hw : Tendsto (fun n => scale (u n)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (ν n).real {z | ¬ NetworkRegion K U x
      (estimate (u n) (Z n) (dates d) feature z) (shrinking (u n)) ρ δ}) atTop (𝓝 0) := by
  exact CalibratedDates.network_consistency hk hK hx hu hxu hp ν Z u sample hw hδ

end

section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

theorem unknown_loss {r t : ℝ} (f : ℝ → ℝ) :
    meet 1 r (f ∘ clip r) = meet 1 t (f ∘ clip t) := by
  exact CalibratedDates.unknown_loss f

end

section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

theorem single_hybrid_sample (p : Gall) (τ : ℝ) {j : Pair} (hj : j ≠ .both) :
    pairLaw {p with join := τ} j = pairLaw p j := by
  exact CalibratedDates.single_hybrid_sample p τ hj

end

section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

theorem minimum_collapse (h : Reports Q w Y P ρ d) (hp : Marginals x P) :
    let p := mean ρ (dates d) (expectation P) feature (none,false)
    0 < p ∧
    Q.real {z | ∀ i, 0 < Y i z (0,false)} ≤ risk Index w (p/2) := by
  exact CalibratedDates.minimum_collapse h hp

end

end CalibratedDatesChallenge
