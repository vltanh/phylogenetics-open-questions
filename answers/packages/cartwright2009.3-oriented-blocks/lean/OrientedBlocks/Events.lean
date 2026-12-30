module

public import OrientedBlocks.Phases

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {b : Parameters} {em : Emissions σ} {q : ℝ}
  {f g k r : WordPair σ → ℝ}

theorem convolve_order (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) (hk : f ≤ k) (hr : g ≤ r) :
    convolve f g ≤ convolve k r := by
  intro p
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul (hk _) (hr _) (hg _) ((hf _).trans (hk _))

theorem directed_range [Fintype σ] (hb : valid b) (he : validEmissions em)
    (i : Fin 2) (ins : Bool) :
    (∀ p, 0 ≤ directed b em i ins p) ∧ directed b em i ins ≤ cycleWeight b em := by
  have h₀ := ancestor_nonneg hb he
  have h₁ := (first_sum (w := 1) (z := 1) hb he (by simp)).1
  have h₂ := (second_sum (w := 1) (z := 1) hb he (by simp)).1
  have block (f g k r : WordPair σ → ℝ)
      (hf : (∀ p, 0 ≤ f p) ∧ f ≤ k) (hg : (∀ p, 0 ≤ g p) ∧ g ≤ r) :
      (∀ p, 0 ≤ convolve f g p) ∧ convolve f g ≤ convolve k r :=
    ⟨convolve_nonneg hf.1 hg.1,convolve_order hf.1 hg.1 hf.2 hg.2⟩
  have mask (f : WordPair σ → ℝ) (hf : ∀ p, 0 ≤ f p) (P : WordPair σ → Prop)
      [DecidablePred P] : (∀ p, 0 ≤ if P p then f p else 0) ∧
        (fun p => if P p then f p else 0) ≤ f :=
    ⟨fun p => ite_nonneg (hf p) le_rfl,fun p => by dsimp;split;exact le_rfl;exact hf p⟩
  have pos (f : WordPair σ → ℝ) (hf : ∀ p, 0 ≤ f p) :
      (∀ p, 0 ≤ if p.1.length+p.2.length = 0 then 0 else f p) ∧
      (fun p => if p.1.length+p.2.length = 0 then 0 else f p) ≤ f :=
    ⟨fun p => ite_nonneg le_rfl (hf p),fun p => by dsimp;split;exact hf p;exact le_rfl⟩
  cases ins
  · exact block _ _ _ _ (block _ _ _ _ (mask _ h₀ _) ⟨h₁,le_rfl⟩) ⟨h₂,le_rfl⟩
  · by_cases hi : i = 0
    · simp only [directed,ite_true,hi]
      exact block _ _ _ _ (block _ _ _ _ ⟨h₀,le_rfl⟩ (pos _ h₁)) ⟨h₂,le_rfl⟩
    · simp only [directed,ite_true,hi,ite_false]
      exact block _ _ _ _ (block _ _ _ _ ⟨h₀,le_rfl⟩ ⟨h₁,le_rfl⟩) (pos _ h₂)

theorem mark_bound (hk : ∀ p, 0 ≤ k p) (hr : ∀ p, 0 ≤ r p) (hl : r ≤ k) (n : ℕ) :
    (∀ p, 0 ≤ markedCycles k r n p) ∧
    markedCycles k r n ≤ fun p => (n:ℝ)*repeatedCycles k n p := by
  induction n with
  | zero => exact ⟨fun _ => le_rfl,fun p => by simp [markedCycles]⟩
  | succ n ih =>
    have h (n : ℕ) : ∀ p, 0 ≤ repeatedCycles k n p := by
      induction n with
      | zero => exact (empty_sum 1 1).1
      | succ n h => exact convolve_nonneg h hk
    refine ⟨fun p => add_nonneg (convolve_nonneg ih.1 hk p) (convolve_nonneg (h n) hr p),?_⟩
    intro p
    refine (add_le_add ((convolve_order ih.1 hk ih.2 le_rfl) p)
      ((convolve_order (h n) hr le_rfl hl) p)).trans ?_
    simp [convolve_scale,repeatedCycles,add_mul]

theorem mark_sum [Fintype σ] (hq : 0 < q ∧ q < 1) (hb : valid b) (he : validEmissions em)
    (hr : ∀ p, 0 ≤ r p) (hl : r ≤ cycleWeight b em) (p : WordPair σ) :
    HasSum (fun n => q^n*markedCycles (cycleWeight b em) r n p)
      (forwardMarks q (cycleWeight b em) r p) := by
  have hk := (cycle_sum (w := 1) (z := 1) hb he (by simp) (by simp)).1
  have hn := mark_bound hk hr hl
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hq.1.le n) ((hn n).1 p)) ?_ (geom_moment hq.1.le hq.2)
  intro n
  rw [mul_comm (_:ℝ) (q^n)]
  refine mul_le_mul_of_nonneg_left (((hn n).2 p).trans ?_) (pow_nonneg hq.1.le n)
  exact (mul_le_of_le_one_right (by positivity) (repeat_range hb he n p).2).trans
    (by simp)

theorem marked_solves [Fintype σ] (hq : 0 < q ∧ q < 1) (hb : valid b)
    (he : validEmissions em) (hr : ∀ p, 0 ≤ r p) (hl : r ≤ cycleWeight b em) :
    solves q (cycleWeight b em)
      (fun p => q*convolve (forward q (cycleWeight b em)) r p)
      (forwardMarks q (cycleWeight b em) r) := by
  intro p
  have hm := mark_sum hq hb he hr hl
  have hs := ((convolve_series _ r _ _ (forward_sum hq hb he) p).mul_left q).add
    ((convolve_series _ (cycleWeight b em) _ _ hm p).mul_left q)
  rw [←(hm p).tsum_eq,(hm p).summable.tsum_eq_zero_add,←hs.tsum_eq]
  simp [markedCycles,pow_succ',mul_assoc,mul_add,add_comm]

/-- `cor:counts` Marked history totals solve a phased recurrence with an explicit input. -/
theorem directed_phases [Fintype σ] (hq : 0 < q ∧ q < 1) (hb : valid b)
    (he : validEmissions em) (i : Fin 2) (ins : Bool) :
    let k := cycleWeight b em
    let r := directed b em i ins
    let seed := fun p => q*convolve (forward q k) r p
    (∃ B C, phasedWith q b em seed (forwardMarks q k r) B C) ∧
    ∀ p, (∑' n, geometricCount q n * markedCycles k r n p) =
      (1-q)*forwardMarks q k r p := by
  obtain ⟨hr,hl⟩ := directed_range hb he i ins
  exact ⟨phased_from_solution hq hb (marked_solves hq hb he hr hl),fun p => by
    simp_rw [geometricCount,forwardMarks,←tsum_mul_left,mul_assoc]⟩
end OrientedBlocks
