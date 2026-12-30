module

public import OrientedBlocks.ForwardDefs
public import OrientedBlocks.Minimal

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {em : Emissions σ} {b : Parameters} {q : ℝ}
  {A A' k seed : WordPair σ → ℝ}

theorem convolve_scale (f g : WordPair σ → ℝ) (p : WordPair σ) (a : ℝ) :
    convolve (fun w => a*f w) g p = a*convolve f g p := by
  simp [convolve,Finset.mul_sum,mul_assoc]

theorem convolve_series (f : ℕ → WordPair σ → ℝ) (g a : WordPair σ → ℝ) (q : ℝ)
    (h : ∀ p, HasSum (fun n => q^n*f n p) (a p)) (p : WordPair σ) :
    HasSum (fun n => q^n*convolve (f n) g p) (convolve a g p) := by
  simp_rw [convolve,mul_sum,←mul_assoc]
  refine hasSum_sum (fun i _ => hasSum_sum (fun j _ => ?_))
  exact (h _).mul_right _

theorem convolve_positive (f g : WordPair σ → ℝ) (p : WordPair σ) :
    convolve f g p = g ([],[]) * f p + convolvePositive f g p := by
  let zeroPart := fun w : WordPair σ => if w.1.length + w.2.length = 0 then g w else 0
  let rest := fun w : WordPair σ => if w.1.length + w.2.length = 0 then 0 else g w
  have he : g = zeroPart + rest := by
    funext p
    simp only [zeroPart,rest,Pi.add_apply]
    split <;> simp
  have h : convolve f zeroPart p = g ([],[]) * f p := by
    unfold convolve
    rw [sum_eq_single_of_mem p.1.length (by simp)]
    · rw [sum_eq_single_of_mem p.2.length (by simp)]
      · simp [zeroPart,mul_comm]
      · intro j hj ne
        have hlt : j < p.2.length := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) ne
        simp [zeroPart,hlt.not_ge]
    · intro i hi ne
      have hlt : i < p.1.length := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) ne
      simp [zeroPart,hlt.not_ge]
  calc
    _ = convolve f (zeroPart + rest) p := by rw [←he]
    _ = _ := by rw [convolve_right_add,Pi.add_apply,h]; rfl

theorem positive_congr (g : WordPair σ → ℝ) (p : WordPair σ)
    (h : ∀ t, t.1.length+t.2.length < p.1.length+p.2.length → A t = A' t) :
    convolvePositive A g p = convolvePositive A' g p := by
  unfold convolvePositive convolve
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  simp only [List.length_drop]
  split
  · simp
  · rw [h _ (by simp only [List.length_take]; omega)]

theorem solves_unique (hd : q * k ([],[]) < 1)
    (h : solves q k seed A) (h' : solves q k seed A') : A = A' := by
  funext p
  suffices ∀ n : ℕ, ∀ p : WordPair σ, p.1.length+p.2.length = n → A p = A' p from
    this _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    have eq := positive_congr (A := A) (A' := A') k p (fun t ht =>
      ih _ (ht.trans_eq hp) t rfl)
    have hs := h p
    have hs' := h' p
    rw [convolve_positive,eq] at hs
    rw [convolve_positive] at hs'
    apply mul_left_cancel₀ (sub_pos.mpr hd).ne'
    linarith

theorem forward_sum [Fintype σ] (hq : 0 < q ∧ q < 1)
    (hb : valid b) (he : validEmissions em) (p : WordPair σ) :
    HasSum (fun n => q^n*repeatedCycles (cycleWeight b em) n p)
      (forward q (cycleWeight b em) p) :=
  (Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hq.1.le _) (repeat_range hb he n p).1)
    (fun n => mul_le_of_le_one_right (pow_nonneg hq.1.le _) (repeat_range hb he n p).2)
    (summable_geometric_of_lt_one hq.1.le hq.2)).hasSum

theorem forward_solves [Fintype σ] (hq : 0 < q ∧ q < 1)
    (hb : valid b) (he : validEmissions em) :
    solves q (cycleWeight b em) emptyWeight (forward q (cycleWeight b em)) := by
  intro p
  have h := forward_sum hq hb he
  have hs := (convolve_series _ (cycleWeight b em) _ _ h p).mul_left q
  rw [←(h p).tsum_eq,(h p).summable.tsum_eq_zero_add,←hs.tsum_eq]
  simp [repeatedCycles,pow_succ',mul_assoc]
end OrientedBlocks
