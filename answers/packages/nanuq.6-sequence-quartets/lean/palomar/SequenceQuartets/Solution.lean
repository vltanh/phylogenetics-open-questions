module

public import SequenceQuartets

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Classical ENNReal NNReal Topology
open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq SequenceQuartets

namespace SequenceQuartetsChallenge

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

theorem anchor_exists (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {q : Finset X} (hq : q.card = 4) : Anchor N q := by
  exact SequenceQuartets.anchor_exists hN hBin hLevel hq

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

theorem quartet_display (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (s : QuartetTree X) : retains (supports N) s ↔ GroveDisplays N s := by
  exact SequenceQuartets.quartet_display hN hBin hLevel s

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

omit [Fintype E] in
theorem unique_cut [Nonempty X] (hN : N.IsPhylogenetic) {s s' : QuartetTree X}
    (hs : InducedCutSplit N s) (hs' : GroveDisplays N s') (ht : s'.taxa = s.taxa) :
    s' = s := by
  exact SequenceQuartets.unique_cut hN hs hs' ht

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

theorem resolve_correct (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {q : Finset X} (hq : q.card = 4) (T : Finset X → X → Prop)
    (hT : ∀ P ⊆ q, P.card = 2 → ∀ x ∈ q \ P, (T P x ↔ supports N P x)) :
    resolve T q = networkClass N q := by
  exact SequenceQuartets.resolve_correct hN hBin hLevel hq T hT

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

theorem pipeline (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (T : Finset X → X → Prop)
    (hT : ∀ P : Finset X, P.card = 2 → ∀ x ∉ P, (T P x ↔ supports N P x)) :
    Recovered hN hX (resolve T) := by
  exact SequenceQuartets.pipeline hN hBin hLevel hX T hT

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {r : ℝ} {x y z X' Y' Z' : J → ℝ} {P Q R : Prop} {p : J}

theorem triple_bracket (h : Profile (One none) (Two none p) P Q R x y z)
    (hx : Near r X' x) (hy : Near r Y' y) (hz : Near r Z' z) :
    (required p r X' Y' Z' → P) ∧ (P → possible p r X' Y' Z') := by
  exact SequenceQuartets.triple_bracket h hx hy hz

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {r : ℝ} {x y z X' Y' Z' : J → ℝ} {P Q R : Prop} {p : J}

theorem triple_exact (h : Profile (One (some r)) (Two (some r) p) P Q R x y z)
    (hx : Near r X' x) (hy : Near r Y' y) (hz : Near r Z' z) :
    point p r X' Y' Z' ↔ P := by
  exact SequenceQuartets.triple_exact h hx hy hz

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {r : ℝ} {p : J} {F S : X → X → J → ℝ}

theorem decode (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (h : Model N F p (some r)) (ha : Accurate r S F) :
    Recovered hN hX (inference p r S) := by
  exact SequenceQuartets.decode hN hBin hLevel hX h ha

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {r : ℝ} {p : J} {F S : X → X → J → ℝ}

theorem bracket_to_quartet (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {L U : Finset X → X → Prop}
    (h : ∀ P : Finset X, P.card = 2 → ∀ c ∉ P,
      (L P c → supports N P c) ∧ (supports N P c → U P c))
    {q : Finset X} (hq : q.card = 4) :
    admissible L U q (networkClass N q) := by
  exact SequenceQuartets.bracket_to_quartet hN hBin hLevel h hq

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {r : ℝ} {p : J} {F S : X → X → J → ℝ}

theorem contains (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (h : Model N F p none) (ha : Accurate r S F) {q : Finset X} (hq : q.card = 4) :
    region p r S q (networkClass N q) := by
  exact SequenceQuartets.contains hN hBin hLevel h ha hq

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}

omit [Fintype X] [DecidableEq X] [IsProbabilityMeasure P] in
theorem scale_positive (h : Sampling P w Y F) : 0 < scale w := by
  exact SequenceQuartets.scale_positive h

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}

omit [DecidableEq X] in
theorem uniform_error [Fintype J] (h : Sampling P w Y F) (r : ℝ) (hr : 0 ≤ r) :
    P.real {z | ¬ Accurate r (estimate w Y z) F} ≤ risk X J w r := by
  exact SequenceQuartets.uniform_error h r hr

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}
variable [Fintype J]

omit [DecidableEq X] in
theorem calibrate [Nonempty X] [Nonempty J] (hv : 0 < scale w)
    {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1) :
    risk X J w (cutoff X J w α) = α := by
  exact SequenceQuartets.calibrate hv hα h1

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}
variable [Fintype J]

theorem confidence (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (h : Model N F p none) (sample : Sampling P w Y F) (r : ℝ) (hr : 0 ≤ r) :
    P.real {z | ∃ q : Finset X, q.card = 4 ∧
      ¬ region p r (estimate w Y z) q (networkClass N q)} ≤ risk X J w r := by
  exact SequenceQuartets.confidence hN hBin hLevel h sample r hr

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}
variable [Fintype J]

theorem recovery (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (r : ℝ) (hr : 0 ≤ r)
    (h : Model N F p (some r)) (sample : Sampling P w Y F) :
    P.real {z | ¬ Recovered hN hX (inference p r (estimate w Y z))} ≤ risk X J w r := by
  exact SequenceQuartets.recovery hN hBin hLevel hX r hr h sample

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}
variable [Fintype J]

theorem finite_alignment (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1)
    (sample : Sampling P w Y F) :
    P.real {z |
      (Model N F p none → ∀ q : Finset X, q.card = 4 →
        region p (cutoff X J w α) (estimate w Y z) q (networkClass N q)) ∧
      (Model N F p (some (cutoff X J w α)) →
        Recovered hN hX (inference p (cutoff X J w α) (estimate w Y z)))} ≥ 1 - α := by
  exact SequenceQuartets.finite_alignment hN hBin hLevel hX hα h1 sample

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}
variable {r : ℕ → ℝ}

omit [Fintype V] [Fintype E] in
theorem eventual_margin (h : Model N F p (some 0)) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Model N F p (some (r n)) := by
  exact SequenceQuartets.eventual_margin h hr

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}
variable {r : ℕ → ℝ}
variable [Fintype J] {K : ℕ → Type*} [∀ n, Fintype (K n)] {u : ∀ n, K n → ℝ}

omit [DecidableEq X] in
theorem shrinking_risk (X J : Type*) [Fintype X] [Fintype J]
    (hv : ∀ n, 0 < scale (u n)) (hu : Tendsto (fun n => scale (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => shrinking (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => risk X J (u n) (shrinking (u n))) atTop (𝓝 0) := by
  exact SequenceQuartets.shrinking_risk X J hv hu

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {J : Type*}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}
variable {r : ℕ → ℝ}
variable [Fintype J] {K : ℕ → Type*} [∀ n, Fintype (K n)] {u : ∀ n, K n → ℝ}

theorem consistent (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (h : Model N F p (some 0))
    {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
    (μ : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, K n → B n → X → X → J → ℝ)
    (sample : ∀ n, Sampling (μ n) (u n) (Z n) F)
    (hu : Tendsto (fun n => scale (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real {z |
      ¬ Recovered hN hX (inference p (shrinking (u n)) (estimate (u n) (Z n) z))})
        atTop (𝓝 0) := by
  exact SequenceQuartets.consistent hN hBin hLevel hX h μ Z sample hu

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}

omit [DecidableEq A] in
theorem trace_order {x y : Matrix A A ℝ} (h : (y-x).PosSemidef) :
    x.trace ≤ y.trace ∧ (x.trace < y.trace ↔ y ≠ x) := by
  exact SequenceQuartets.trace_order h

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}

omit [Fintype V] [Fintype E] [DecidableEq A] in
theorem matrix_weak (h : MatrixLaw N M False) :
    Model N (channels M) none none := by
  exact SequenceQuartets.matrix_weak h

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}

omit [Fintype V] [Fintype E] [DecidableEq A] in
theorem matrix_separated (h : MatrixLaw N M True) :
    Model N (channels M) none (some 0) := by
  exact SequenceQuartets.matrix_separated h

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}

omit [DecidableEq A] [Fintype A] in
theorem cycle_shape (x U V : Matrix A A ℝ) (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hU₀ : U ≠ 0) (hV₀ : V ≠ 0) {γ : ℝ} (hγ : 0 < γ) (h1 : γ < 1) :
    cycleMix x U V γ ↔ γ • U ≠ (1-γ) • V := by
  exact SequenceQuartets.cycle_shape x U V hU hV hU₀ hV₀ hγ h1

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}

omit [DecidableEq A] in
theorem cycle_exception (U V : Matrix A A ℝ) (hU : U.PosSemidef) (hV : V.PosSemidef)
    (hU₀ : U ≠ 0) (hV₀ : V ≠ 0) (γ : ℝ) (h : γ • U = (1-γ) • V) :
    γ = V.trace / (U.trace + V.trace) := by
  exact SequenceQuartets.cycle_exception U V hU hV hU₀ hV₀ γ h

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : I → ℕ} {w : I → ℝ} {v : ∀ i, Fin (n i) → ℝ}
variable {Z : ∀ i, Ω → Fin (n i) → X → A}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem tally_trace (x y : A) : (tally x y).trace = if x = y then 1 else 0 := by
  exact SequenceQuartets.tally_trace x y

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : I → ℕ} {w : I → ℝ} {v : ∀ i, Fin (n i) → ℝ}
variable {Z : ∀ i, Ω → Fin (n i) → X → A}

omit [Fintype X] [DecidableEq X] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem agreement {k : ℕ} (u : Fin k → ℝ) (B : Fin k → X → A) (a b : X) :
    (table u B a b).trace = ∑ j, u j * (if B j a = B j b then 1 else 0) := by
  exact SequenceQuartets.agreement u B a b

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : I → ℕ} {w : I → ℝ} {v : ∀ i, Fin (n i) → ℝ}
variable {Z : ∀ i, Ω → Fin (n i) → X → A}

omit [DecidableEq X] in
theorem block_sampling (h : Alignment P w v Z M) :
    Sampling P w (observations v Z) (channels M) := by
  exact SequenceQuartets.block_sampling h

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : I → ℕ} {w : I → ℝ} {v : ∀ i, Fin (n i) → ℝ}
variable {Z : ∀ i, Ω → Fin (n i) → X → A}

theorem sequence_region (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1)
    (h : MatrixLaw N M False) (ha : Alignment P w v Z M) :
    P.real {z | ∃ q : Finset X, q.card = 4 ∧
      ¬ region none (cutoff X (Option (A × A)) w α)
        (estimate w (observations v Z) z) q (networkClass N q)} ≤ α := by
  exact SequenceQuartets.sequence_region hN hBin hLevel hX hα h1 h ha

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : I → ℕ} {w : I → ℝ} {v : ∀ i, Fin (n i) → ℝ}
variable {Z : ∀ i, Ω → Fin (n i) → X → A}

theorem sequence_consistency (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (h : MatrixLaw N M True)
    {B K : ℕ → Type*} [∀ m, MeasurableSpace (B m)] [∀ m, Fintype (K m)]
    (μ : ∀ m, Measure (B m)) [∀ m, IsProbabilityMeasure (μ m)]
    (length : ∀ m, K m → ℕ) (u : ∀ m, K m → ℝ) (t : ∀ m i, Fin (length m i) → ℝ)
    (data : ∀ m i, B m → Fin (length m i) → X → A)
    (sample : ∀ m, Alignment (μ m) (u m) (t m) (data m) M)
    (hu : Tendsto (fun m => scale (u m)) atTop (𝓝 0)) :
    Tendsto (fun m => (μ m).real {z | ¬ Recovered hN hX
      (inference none (shrinking (u m)) (estimate (u m) (observations (t m) (data m)) z))})
      atTop (𝓝 0) := by
  exact SequenceQuartets.sequence_consistency hN hBin hLevel hX h μ length u t data sample hu

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

theorem marker_normalized (h : Rates u v) (hp : ∀ d, 0 < θ d) (ht : ∑ d, θ d = 1) :
    (∀ y, 0 ≤ markerLaw N θ u v y) ∧ (∑ y, markerLaw N θ u v y) = 1 := by
  exact SequenceQuartets.marker_normalized h hp ht

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

omit [Fintype X] [DecidableEq X] in
theorem score_range (h : Rates u v) (y : X → Bool) (a b c : X) :
    markerScore u v y a b c ∈ Set.Icc 0 1 := by
  exact SequenceQuartets.score_range h y a b c

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

omit [Fintype V] [Fintype E] in
theorem emission_identity (u v : X → ℝ) (d : N.ParentChoice × V) (a b c : X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ y : X → Bool, (∏ x, emission u v x (marked N d x) (y x)) * raw u v y a b c) =
      if {a,b} ⊆ N.displayedCluster d.1 d.2 ∧ c ∉ N.displayedCluster d.1 d.2 then
        attenuation u v a b c else 0 := by
  exact SequenceQuartets.emission_identity u v d a b c hab hac hbc

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

theorem marker_mean (h : Rates u v) (hp : ∀ d, 0 < θ d) (ht : ∑ d, θ d = 1)
    (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    markerMean N θ u v a b c = (1 + attenuation u v a b c * mass N θ a b c) / 2 := by
  exact SequenceQuartets.marker_mean h hp ht a b c hab hac hbc

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

theorem marker_signal (h : Rates u v) (hp : ∀ d, 0 < θ d) (a b c : X) :
    0 < attenuation u v a b c * mass N θ a b c ↔ supports N {a,b} c := by
  exact SequenceQuartets.marker_signal h hp a b c

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

omit [IsProbabilityMeasure P] in
theorem marker_sampling (sample : MarkerSample P N θ u v Y) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    Sampling P w (markerData u v Y) (markerMean N θ u v) := by
  exact SequenceQuartets.marker_sampling sample hw hw1

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

theorem marker_decode (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (h : Rates u v) (hp : ∀ d, 0 < θ d) (ht : ∑ d, θ d = 1)
    {S : X → X → X → ℝ} {r : ℝ} (ha : Accurate r S (markerMean N θ u v)) :
    (∀ q : Finset X, q.card = 4 →
      admissible (markerCall r S) (markerCall (-r) S) q (networkClass N q)) ∧
    (markerMargin N θ u v r → Recovered hN hX (resolve (markerCall r S))) := by
  exact SequenceQuartets.marker_decode hN hBin hLevel hX h hp ht ha

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

theorem marker_finite (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (sample : MarkerSample P N θ u v Y)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (r : ℝ) (hr : 0 ≤ r) :
    P.real {z | let S := estimate w (markerData u v Y) z
      ¬ ((∀ q : Finset X, q.card = 4 →
        admissible (markerCall r S) (markerCall (-r) S) q (networkClass N q)) ∧
      (markerMargin N θ u v r → Recovered hN hX (resolve (markerCall r S))))} ≤ risk X X w r := by
  exact SequenceQuartets.marker_finite hN hBin hLevel hX sample hw hw1 r hr

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

theorem marker_eventual (h : Rates u v) (hp : ∀ d, 0 < θ d)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, markerMargin N θ u v (r n) := by
  exact SequenceQuartets.marker_eventual h hp hr

end

section

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
variable {u v : X → ℝ} {θ : N.ParentChoice × V → ℝ} {w : I → ℝ} {Y : I → Ω → X → Bool}

theorem marker_consistency (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X)
    {B K : ℕ → Type*} [∀ n, MeasurableSpace (B n)] [∀ n, Fintype (K n)]
    (μ : ∀ n, Measure (B n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, K n → B n → X → Bool) (sample : ∀ n, MarkerSample (μ n) N θ u v (Z n))
    (α : ∀ n, K n → ℝ) (hα : ∀ n i, 0 ≤ α n i) (hα1 : ∀ n, ∑ i, α n i = 1)
    (hu : Tendsto (fun n => scale (α n)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).real {z | ¬ Recovered hN hX
      (resolve (markerCall (shrinking (α n)) (estimate (α n) (markerData u v (Z n)) z)))})
      atTop (𝓝 0) := by
  exact SequenceQuartets.marker_consistency hN hBin hLevel hX μ Z sample α hα hα1 hu

end

end SequenceQuartetsChallenge
