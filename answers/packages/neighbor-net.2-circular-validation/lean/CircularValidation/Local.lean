module

public import CircularValidation.Recover
public import CircularValidation.Calibrate
public import CircularValidation.Example

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}

variable {B : Fin n → Prop}


open Filter Topology MeasureTheory

/-- `cor:canonical` Every valid population order assigns the intrinsic weight to represented chords and zero to absent splits. -/
theorem Proof.canonical_split {n : ℕ} (d : Distance n) (B : Fin n → Prop) (b : properSide B)
    (σ : Order n) (h : circular (inOrder σ d)) :
    (∀ p ∈ chords n, aligned (B ∘ σ) p → isolation d B = coefficient (inOrder σ d) p) ∧
    ((∀ p ∈ chords n, ¬ aligned (B ∘ σ) p) → isolation d B = 0) := by
  have s := Proof.intrinsic_weight _ h _ (b.reindex σ)
  have t : within 0 d d := by intro i j;simp
  rwa [ (Proof.isolation_error d d 0 t B b σ).1] at s

/-- `cor:fast` Under exact-history compatibility and closed regions the fast witness is consistent in probability. -/
theorem Proof.fast_consistency {n : ℕ} (hn : 4 ≤ n) (d : Distance n) (y : ¬ fourPoint d)
    (a : ∃ σ : Order n, circular (inOrder σ d))
    {H : Type} [Fintype H] (region : H → Set (Distance n)) (order : H → Order n)
    (hc : ∀ h, IsClosed (region h))
    (k : ∀ h, d ∈ region h → circular (inOrder (order h) d))
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j))
    (o : ∀ j, Ω j → Distance n) (path : ∀ j, Ω j → H)
    (f : ∀ j x, o j x ∈ region (path j x))
    (p q : ∀ j, Ω j → Chord n)
    (best : ∀ j x, strongestPair (coefficient (inOrder (order (path j x)) (o j x))) (p j x) (q j x))
    (ε : ℕ → ℝ) (s : Tendsto ε atTop (𝓝 0))
    (t : ∀ δ > 0, Tendsto (fun j => μ j {x | ¬within δ (o j x) d}) atTop (𝓝 0)) :
    Tendsto (fun j => μ j {x | gap (inOrder (order (path j x)) (o j x))
      (witness (p j x) (q j x)) ≤ 4 * ε j}) atTop (𝓝 0) := by
  obtain ⟨r,u,v⟩ := Proof.stable_circular_order d region order hc k
  obtain ⟨l,b,g⟩ := Proof.circular_consistency_radius hn d y a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (t (min r l) (lt_min u b))
  · exact Eventually.of_forall fun _ => bot_le
  filter_upwards [s.eventually (gt_mem_nhds b)] with j w
  apply measure_mono
  intro x h m
  have y := v (o j x) (within.mono m (min_le_left _ _)) (path j x) (f j x)
  exact (g _ (within.mono m (min_le_right _ _)) _ y _ _ (best j x)).not_ge
    (le_trans h (mul_le_mul_of_nonneg_left (le_of_lt w) (by norm_num)))

end
end CircularValidation
