module

public import CasterGTR

set_option autoImplicit false

public noncomputable section

namespace CasterGTRChallenge

open CasterGTRStatement Filter Finset MeasureTheory Topology

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}

theorem pair_means (hπ : ∀ i, 0 < π i) (hq : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (hz : ∀ i, ∑ j, Q i j = 0) (hr : ∀ i j, π i * Q i j = π j * Q j i)
    (a b c d x : ℝ) :
    let E := pairMean π Q a b c d x
    let L := a + b + c + d
    E (matchWeight π) = (P Q L).trace ∧
    E (fun i j k l => matchWeight π i k j l) = (P Q (L + 2*x)).trace ∧
    E (fun i j k l => matchWeight π i l j k) = (P Q (L + 2*x)).trace := by
  exact CasterGTR.pair_means (Q := Q) hπ ⟨hq,hz⟩ hr a b c d x

theorem trace_strict (hπ : ∀ i, 0 < π i) (hq : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (hz : ∀ i, ∑ j, Q i j = 0) (hr : ∀ i j, π i * Q i j = π j * Q j i)
    (hn : ∃ i j, i ≠ j ∧ 0 < Q i j) :
    StrictAnti (fun t => (P Q t).trace) := by
  exact CasterGTR.trace_strictAnti (Q := Q) hπ ⟨hq,hz⟩ hr hn

theorem difference_mean {k : ℝ} {f g : α → ℝ} (π : α → ℝ)
    (hf : Mode Q k f) (hg : Mode Q k g) (q : Fin 3) (s : Leaves → ℝ) (x : ℝ) :
    mean π Q (difference f g) q s x = ![1,-1,0] q * gap π Q k f g (∑ i, s i) x := by
  exact CasterGTR.difference_mean π hf hg q s x

theorem visible_iff_gap_pos (hπ : ∀ i, 0 < π i) (hq : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (hz : ∀ i, ∑ j, Q i j = 0) (f g : α → ℝ) (k L x : ℝ) (hx : 0 < x) :
    Visible Q f g ↔ 0 < gap π Q k f g L x := by
  exact CasterGTR.Repeated.visible_iff_gap_pos (f := f) (g := g) (Q := Q) hπ ⟨hq,hz⟩ k L x hx

theorem block_criterion (hπ : ∀ i, 0 < π i)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i) :
    (∃ k f g, Mode Q k f ∧ Mode Q k g ∧ Visible Q f g) ↔
      ∃ (a : α) (D : Finset α), (∀ x, x ∈ D ↔
        Relation.ReflTransGen (fun i j => 0 < Q i j) a x) ∧
        RepeatedRate (Q.submatrix (Subtype.val : D → α) (Subtype.val : D → α)) := by
  exact CasterGTR.visible_iff_class (Q := Q) hπ ⟨hq,hz⟩ hr

theorem site_average {X : Type*} [DecidableEq X] (z : ℕ → X → α) (n : ℕ) (r x y : X) :
    (∑ k ∈ range n, site z n r (z k) x y) / n =
      if x = r ∨ y = r ∨ x = y then 0
      else ratio (observed z n x r) (observed z n x y) (observed z n y r) := by
  exact CasterGTR.Calibration.site_average z n r x y

theorem ratio_eq {A B C : Matrix α α ℝ} (e : Module.Basis α ℝ (α → ℝ))
    {a b c : α → ℝ} (hA : ∀ i, A.mulVec (e i) = a i • e i)
    (hB : ∀ i, B.mulVec (e i) = b i • e i) (hC : ∀ i, C.mulVec (e i) = c i • e i)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    ratio A B C = ∑ i, b i / (a i * c i) := by
  exact CasterGTR.Calibration.ratio_eq (b := e) hA hB hC ha hc

variable [MeasurableSpace α]

theorem locus_probability (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (b : Bool) (o : Leaves) {v : Leaves → ℝ} {r τ T : ℝ}
    (hv : ∀ i, 0 < v i) (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) (n : ℕ) :
    IsProbabilityMeasure (locus π Q b o v r τ T n) := by
  exact CasterGTRStatement.locus_probability (Q := Q) hπ hn ⟨hq,hz⟩ b o hv hr hτ hT n

variable [MeasurableSingletonClass α]

theorem wins_of_modes (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    {k : ℝ} {f g : α → ℝ} (hf : Mode Q k f) (hg : Mode Q k g) (hi : Visible Q f g)
    {v : Leaves → ℝ} {r : ℝ} (hv : ∀ i, 0 < v i) (hr : 0 < r) :
    Wins π Q v r (difference f g) := by
  exact CasterGTRStatement.wins_of_modes (Q := Q) hπ hn ⟨hq,hz⟩ hf hg hi hv hr

theorem singles_iff (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => 0 < Q a b) i j)
    (hrev : ∀ i j, π i * Q i j = π j * Q j i)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    RepeatedRate Q ↔ ∀ (v : Leaves → ℝ) (r : ℝ), (∀ i, v i ∈ Set.Ioo l u) →
      r ∈ Set.Ioo l u → ∃ W : Pattern α → ℝ, Wins π Q v r W := by
  exact CasterGTRStatement.singles_iff (Q := Q) hπ hn ⟨hq,hz⟩ hc hrev hl hu

theorem simple_failure (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hrev : ∀ i j, π i * Q i j = π j * Q j i) (hs : ¬ RepeatedRate Q)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ (v : Leaves → ℝ) (r : ℝ), (∀ i, v i ∈ Set.Ioo l u) ∧ r ∈ Set.Ioo l u ∧
      ∀ W : Pattern α → ℝ, ∃ b o τ T, 0 < τ ∧ 0 < T ∧ ∀ᶠ n in atTop,
        let μ := data π Q b o v r τ T n
        limsup (fun k => μ {g | 0 < ∑ i ∈ range k, oriented b (W (g i))}) atTop ≤ 1 / 2 ∧
        ((∃ q s x, (∀ i, 0 ≤ s i) ∧ 0 < x ∧ mean π Q W q s x ≠ 0) →
          ∀ᵐ g ∂μ, ∀ᶠ k in atTop, ∑ i ∈ range k, oriented b (W (g i)) < 0) := by
  exact CasterGTRStatement.simple_failure (Q := Q) hπ hn ⟨hq,hz⟩ hrev hs hl hu

theorem classes_iff (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hrev : ∀ i j, π i * Q i j = π j * Q j i) {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    (∃ k f g, Mode Q k f ∧ Mode Q k g ∧ Visible Q f g) ↔ ∃ W : Pattern α → ℝ,
      ∀ (v : Leaves → ℝ) (r : ℝ), (∀ i, v i ∈ Set.Ioo l u) → r ∈ Set.Ioo l u → Wins π Q v r W := by
  exact CasterGTRStatement.classes_iff (Q := Q) hπ hn ⟨hq,hz⟩ hrev hl hu

open CasterGTRStatement.TreeModel

section Trees

variable {X Ω : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace Ω]
  {σ : SpeciesTree X} {ν : Measure Ω} {ρ : Ω → MSCRateField X}

omit [MeasurableSingletonClass α] in
theorem one_law (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i) :
    IsProbabilityMeasure (geneLaw σ ν ρ π Q) := by
  exact CasterGTRStatement.Comparison.one_law σ hρ hπ hn hq hz hr

theorem single_recovery (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i)
    {k : ℝ} {f g : α → ℝ} (hf : Mode Q k f) (hg : Mode Q k g) (hi : Visible Q f g) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => geneLaw σ ν ρ π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n,
        quartetSupport (fun q => quartetWeight (weight f g) q (z i).2) T)
        (unroot σ.clusters) := by
  exact CasterGTRStatement.Comparison.single_recovery hσ hρ hπ hn hq hz hr hf hg hi

omit [MeasurableSingletonClass α] in
theorem paired_law (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ)
    {p : Ω → α → ℝ} {A : Ω → Matrix α α ℝ}
    (hp : ∀ ω i, 0 < p ω i) (hn : ∀ ω, ∑ i, p ω i = 1)
    (hq : ∀ ω i j, i ≠ j → 0 ≤ A ω i j) (hz : ∀ ω i, ∑ j, A ω i j = 0)
    (hr : ∀ ω i j, p ω i * A ω i j = p ω j * A ω j i)
    (hpm : ∀ i, Measurable fun ω => p ω i) (hm : ∀ i j, Measurable fun ω => A ω i j) :
    IsProbabilityMeasure (pairLaw σ ν ρ p A) := by
  exact CasterGTRStatement.Comparison.paired_law σ hρ hp hn hq hz hr hpm hm

theorem paired_recovery (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    {p : Ω → α → ℝ} {A : Ω → Matrix α α ℝ}
    (hp : ∀ ω i, 0 < p ω i) (hn : ∀ ω, ∑ i, p ω i = 1)
    (hq : ∀ ω i j, i ≠ j → 0 ≤ A ω i j) (hz : ∀ ω i, ∑ j, A ω i j = 0)
    (hr : ∀ ω i j, p ω i * A ω i j = p ω j * A ω j i)
    (ha : ∀ ω, ∃ i j, i ≠ j ∧ 0 < A ω i j)
    (hpm : ∀ i, Measurable fun ω => p ω i) (hm : ∀ i j, Measurable fun ω => A ω i j) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => pairLaw σ ν ρ p A), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n, quartetSupport
        (fun q => quartetWeight (matchWeight (p (z i).1.2)) q (z i).2) T)
        (unroot σ.clusters) := by
  exact CasterGTRStatement.Comparison.paired_recovery hσ hρ hp hn hq hz hr ha hpm hm

theorem frequency_recovery (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) {A : Ω → Matrix α α ℝ}
    (hq : ∀ ω i j, i ≠ j → 0 ≤ A ω i j) (hz : ∀ ω i, ∑ j, A ω i j = 0)
    (hr : ∀ ω i j, π i * A ω i j = π j * A ω j i)
    (ha : ∀ ω, ∃ i j, i ≠ j ∧ 0 < A ω i j)
    (hm : ∀ i j, Measurable fun ω => A ω i j) (a : X) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => pairLaw σ ν ρ (fun _ => π) A), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n, quartetSupport
        (fun q => quartetWeight (matchWeight (firstFrequency a (fun k => (z k).2) n)) q (z i).2) T)
        (unroot σ.clusters) := by
  exact CasterGTRStatement.Comparison.frequency_recovery hσ hρ hπ hn hq hz hr ha hm a

theorem fitted_recovery (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ)
    {m : Finset X → MeasurableSpace Ω} (hind : Independent ν ρ m)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i) (hne : Q ≠ 0) (r : X) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => geneLaw σ ν ρ π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n,
        quartetSupport (fit (site (fun k => (z k).2) n r (z i).2)) T)
        (unroot σ.clusters) := by
  exact CasterGTRStatement.Comparison.fitted_recovery hσ hρ hind hπ hn hq hz hr hne r

end Trees

theorem caterpillar_law (b : Bool) (o : Leaves) {v : Leaves → ℝ} {r τ T : ℝ}
    (hv : ∀ i, 0 < v i) (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) (n : ℕ)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hrev : ∀ i j, π i * Q i j = π j * Q j i) :
    let σ := speciesCat hτ hT n
    let e := taxon b o
    σ.IsBinary ∧
    (∀ i j, i ≠ j → ({i,j} ∈ unroot σ.clusters ↔ mate (e i) (if b then 0 else 1) = e j)) ∧
    IsRateLaw (Measure.dirac ()) (catField v r b o) ∧
    (geneLaw σ (Measure.dirac ()) (catField v r b o) π Q).map (fun p => p.2 ∘ e.symm) =
      locus π Q b o v r τ T n := by
  exact CasterGTRStatement.Comparison.caterpillar_law b o hv hr hτ hT n hπ hn hq hz hrev

theorem fitted_reversal (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i) (hne : Q ≠ 0)
    {L H u g₀ g₁ : ℝ} (hLH : 0 < L ∧ L < H) (hu : 0 < u) (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ hδ : 0 < δ,
      (balanced hδ).IsBinary ∧ other ≠ unroot (balanced hδ).clusters ∧
      ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ =>
        geneLaw (balanced hδ) coin (shared L H u g₀ g₁) π Q),
      ∀ᶠ n in atTop, ∀ r : Fin 4,
        IsUniqueMax (fun T => ∑ i ∈ range n,
          quartetSupport (fit (site (fun k => (z k).2) n r (z i).2)) T) other := by
  exact CasterGTRStatement.Comparison.fitted_reversal hπ hn hq hz hr hne hLH hu hg₀ hg

theorem hidden_speeds (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hq : ∀ i j, i ≠ j → 0 ≤ Q i j) (hz : ∀ i, ∑ j, Q i j = 0)
    (hr : ∀ i j, π i * Q i j = π j * Q j i)
    (f : Module.Basis α ℝ (α → ℝ)) {k : α → ℝ} (hm : ∀ i, Mode Q (k i) (f i))
    (hs : Function.Injective k) (z : α) (hc : ∀ u, f z u = 1) (hk : k z = 0)
    (hf : ∀ a b c d, a ≠ z → b ≠ z → c ≠ z → d ≠ z →
      ∑ u, π u * (f a u * f b u) * (f c u * f d u) ≠ 0)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    EqualLaws π Q ε := by
  exact CasterGTR.Speed.equal_laws (Q := Q) (b := f) hπ hn ⟨hq,hz⟩ hr hm hs hc hk hf he he'

theorem no_lumping (i j : Fin 4) (h : i ≠ j) (D : Finset (Fin 4))
    (hd : D.Nonempty) (hi : i ∉ D) (hj : j ∉ D) :
    ∑ a ∈ D, exampleQ i a ≠ ∑ a ∈ D, exampleQ j a := by
  exact CasterGTR.Speed.Example.no_lumping i j h D hd hi hj

theorem common_law {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    (∀ i, 0 < composition i) ∧ ∑ i, composition i = 1 ∧
    (∀ i j, i ≠ j → 0 < exampleQ i j) ∧ (∀ i, ∑ j, exampleQ i j = 0) ∧
    (∀ i j, composition i * exampleQ i j = composition j * exampleQ j i) ∧
    EqualLaws composition exampleQ ε := by
  exact ⟨CasterGTR.Speed.Example.positive, CasterGTR.Speed.Example.unit_sum, CasterGTR.Speed.Example.offdiag, CasterGTR.Speed.Example.valid.2, CasterGTR.Speed.Example.reversible, CasterGTR.Speed.Example.hidden he he'⟩

omit [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] in
theorem accuracy (μ : Fin 3 → Measure (Pattern α)) (hp : ∀ q, IsProbabilityMeasure (μ q))
    (he : ∀ q q', μ q = μ q') (T : (ℕ → Pattern α) → Fin 3) (ht : Measurable T) :
    ∑ q, (Measure.infinitePi (fun _ : ℕ => μ q)).real {p | T p = q} = 1 := by
  exact CasterGTR.Speed.accuracy μ hp he T ht

end CasterGTRChallenge
