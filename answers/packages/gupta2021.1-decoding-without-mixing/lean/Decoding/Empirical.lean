module
public import Decoding.Columns

@[expose] public noncomputable section

namespace Decoding

variable {X : Type} [DecidableEq X] {n : ℕ} {rows : Rows X n}
  {A B : Alignment X} {samples : List (Alignment X)}

def average {Y : Type} (l : List Y) (f : Y → ℝ) : ℝ :=
  (l.map f).sum / l.length

theorem avgAdd {Y : Type} (l : List Y) (f g : Y → ℝ) :
    average l (fun a => f a + g a) = average l f + average l g := by
  rw [average, List.sum_map_add, add_div]
  rfl

theorem avgConst {Y : Type} (l : List Y) (hne : l ≠ []) (c : ℝ) :
    average l (fun _ => c) = c := by
  have hl : (l.length : ℝ) ≠ 0 := by simpa using hne
  change ((l.map (Function.const _ c)).sum / (l.length : ℝ)) = c
  rw [List.map_const, List.sum_replicate, nsmul_eq_mul, div_eq_iff hl, mul_comm]

theorem avgMono {Y : Type} {l : List Y} {f g : Y → ℝ}
    (h : ∀ a ∈ l, f a ≤ g a) : average l f ≤ average l g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem avgHit (c : Finset X) (w : ℝ) (l : List (Alignment X)) :
    average l (fun a => if c ∈ a then w else 0) = frequency l c * w := by
  have aux (s : List (Alignment X)) :
      (s.map fun a => if c ∈ a then w else 0).sum =
        ((s.filter fun a => decide (c ∈ a)).length : ℝ) * w := by
    induction s with
    | nil => simp
    | cons a t ih =>
      by_cases h : c ∈ a <;> simp [h, ih, add_mul, add_comm]
  rw [average, aux, frequency]
  ring

omit [DecidableEq X] in
theorem avgExchange {Y : Type} [Fintype X] (l : List Y) (f : Y → X → ℝ) :
    average l (fun a => ∑ x, f a x) = ∑ x, average l (fun a => f a x) := by
  simp only [average, exchange, Finset.sum_div]

variable [Fintype X]

theorem riskAt (hne : samples ≠ []) (good : ∀ s ∈ samples, WellFormed rows s)
    (hb : WellFormed rows B) :
    risk samples B = ∑ x, (1 - frequency samples (columnAt B x)) := by
  have e (s : Alignment X) : (mismatch s B : ℝ) =
      ∑ x, if columnAt s x ≠ columnAt B x then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    rfl
  change average samples (fun s => (mismatch s B : ℝ)) = _
  simp_rw [e]
  rw [avgExchange]
  apply Finset.sum_congr rfl
  intro x _
  apply eq_sub_of_add_eq
  rw [← mul_one (frequency _ _), ← avgHit, ← avgAdd]
  convert avgConst samples hne 1 using 1
  unfold average
  congr 2
  apply List.map_congr_left
  intro s hs
  simp only [atIff (good s hs) hb x]
  by_cases h : columnAt s x = columnAt B x <;> simp [h]

theorem traceAverage (good : ∀ s ∈ samples, WellFormed rows s) :
    average samples (score samples) =
      ∑ x, average samples (fun a => frequency samples (columnAt a x)) := by
  rw [← avgExchange]
  unfold average
  rw [List.map_congr_left fun a ha => scoreAt (good a ha) samples]

omit [Fintype X] in
theorem freqNonneg (samples : List (Alignment X)) (c : Finset X) :
    0 ≤ frequency samples c := by
  unfold frequency
  positivity

omit [Fintype X] in
theorem squareBound (good : ∀ s ∈ samples, WellFormed rows s)
    (ha : WellFormed rows A) (hb : WellFormed rows B) (x : X) :
    (if columnAt A x ≠ columnAt B x then (1 : ℝ) else 0) ≤
      2 * ((1 - frequency samples (columnAt B x)) +
        average samples (fun a => frequency samples (columnAt a x)) -
        frequency samples (columnAt A x)) := by
  let p := frequency samples (columnAt A x)
  let q := frequency samples (columnAt B x)
  let f := fun a => frequency samples (columnAt a x)
  have lower (s : Alignment X) (hs : s ∈ samples) :
      (if columnAt A x ∈ s then p else 0) ≤ f s := by
    simp only [atIff (good s hs) ha x]
    split
    next h => simp [f,p,h]
    next => exact freqNonneg _ _
  split
  next h =>
    have aux : p * p + q * q ≤ average samples f := by
      unfold p q
      rw [← avgHit, ← avgHit, ← avgAdd]
      apply avgMono
      intro s hs
      by_cases hq : columnAt B x ∈ s
      ·
        have hsa := (atIff (good s hs) hb x).mp hq
        have hna : columnAt A x ∉ s := fun he =>
          h (((atIff (good s hs) ha x).mp he).symm.trans hsa)
        simp [hna,f,hsa,hq]
      · rw [ite_eq_right hq, add_zero]; exact lower s hs
    change (1 : ℝ) ≤ 2 * ((1 - q) + average samples f - p)
    nlinarith [sq_nonneg (p-1/2), sq_nonneg (q-1/2)]
  next h =>
    have aux : p * p ≤ average samples f := by
      unfold p
      rw [← avgHit]
      exact avgMono lower
    rw [← not_ne_iff.mp h]
    change (0 : ℝ) ≤ 2 * ((1 - p) + average samples f - p)
    nlinarith [sq_nonneg (p-1)]

end Decoding
