module
public import FounderARG.Core

public section

open scoped BigOperators

namespace FounderARG

variable {S : Type*} [DecidableEq S] [Fintype S]

omit [DecidableEq S] in
theorem next_normalizes (K : Matrix S S ℝ) (rest : List (Matrix S S ℝ))
    (h : S → ℝ) (x : S) (hp : 0 < continuation (K :: rest) h x) :
    ∑ y, conditionalNext K rest h x y = 1 := by
  simp only [conditionalNext, ← Finset.sum_div]
  exact div_self hp.ne'

omit [DecidableEq S] in
theorem continuation_nonneg (ks : List (Matrix S S ℝ)) (h : S → ℝ)
    (hn : ∀ K ∈ ks, ∀ i j, 0 ≤ K i j) (hh : ∀ x, 0 ≤ h x) (x : S) :
    0 ≤ continuation ks h x := by
  induction ks generalizing x with
  | nil => exact hh x
  | cons K ks ih =>
      rw [continuation]
      exact Finset.sum_nonneg fun y _ =>
        mul_nonneg (hn K (List.mem_cons_self ..) x y)
          (ih (fun L hL => hn L (List.mem_cons_of_mem _ hL)) y)

omit [DecidableEq S] [Fintype S] in
private theorem last_cons (x y : S) (ys : List S) :
    (y :: ys).getLastD x = ys.getLastD y := by
  cases ys <;> rfl

omit [DecidableEq S] [Fintype S] in
private theorem trace_nonneg (ks : List (Matrix S S ℝ)) (x : S) (ys : List S)
    (hn : ∀ K ∈ ks, ∀ i j, 0 ≤ K i j) :
    0 ≤ traceWeight ks x ys := by
  induction ks generalizing x ys with
  | nil => cases ys <;> simp [traceWeight]
  | cons K ks ih =>
      cases ys with
      | nil => simp [traceWeight]
      | cons y ys =>
          exact mul_nonneg (hn K (List.mem_cons_self ..) x y)
            (ih y ys (fun L hL => hn L (List.mem_cons_of_mem _ hL)))

omit [DecidableEq S] in
private theorem trace_terminal_le (ks : List (Matrix S S ℝ)) (h : S → ℝ)
    (hn : ∀ K ∈ ks, ∀ i j, 0 ≤ K i j) (hh : ∀ x, 0 ≤ h x)
    (x : S) (ys : List S) (hlen : ys.length = ks.length) :
    traceWeight ks x ys * h (ys.getLastD x) ≤ continuation ks h x := by
  induction ks generalizing x ys with
  | nil =>
      have hy : ys = [] := List.length_eq_zero_iff.mp hlen
      simp [hy,traceWeight,continuation]
  | cons K ks ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hr : ∀ L ∈ ks, ∀ i j, 0 ≤ L i j := fun L hL => hn L (List.mem_cons_of_mem _ hL)
          have hnK := hn K (List.mem_cons_self ..) x
          have htail := ih hr y ys (by simpa using hlen)
          rw [traceWeight,last_cons,mul_assoc,continuation]
          exact (mul_le_mul_of_nonneg_left htail (hnK y)).trans
            (Finset.single_le_sum (fun y _ => mul_nonneg (hnK y) (continuation_nonneg ks h hr hh y))
              (Finset.mem_univ y))

theorem positive_founder_path (ks : List (Matrix S S ℝ)) (x z : S)
    (hn : ∀ K ∈ ks, ∀ i j, 0 ≤ K i j) (ys : List S)
    (hlen : ys.length = ks.length) (hz : ys.getLastD x = z)
    (hw : 0 < traceWeight ks x ys) :
    0 < continuation ks (terminal z) x := by
  have hh : ∀ a : S, 0 ≤ terminal z a := fun _ => by unfold terminal; split <;> norm_num
  have h := trace_terminal_le ks (terminal z) hn hh x ys hlen
  rw [hz] at h
  simp [terminal] at h
  exact hw.trans_le h

theorem conditional_trace_exact (ks : List (Matrix S S ℝ)) (x z : S)
    (hn : ∀ K ∈ ks, ∀ i j, 0 ≤ K i j) (ys : List S) (hlen : ys.length = ks.length)
    (hpos : 0 < continuation ks (terminal z) x) :
    conditionalTraceWeight (terminal z) ks x ys =
      traceWeight ks x ys * terminal z (ys.getLastD x) / continuation ks (terminal z) x := by
  have ht : ∀ a : S, 0 ≤ terminal z a := fun _ => by unfold terminal; split <;> norm_num
  induction ks generalizing x ys with
  | nil =>
      have hy : ys = [] := List.length_eq_zero_iff.mp hlen
      simp [hy, conditionalTraceWeight, traceWeight, continuation] at hpos ⊢
      exact (div_self hpos.ne').symm
  | cons K ks ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hr : ∀ L ∈ ks, ∀ i j, 0 ≤ L i j := fun L hL => hn L (List.mem_cons_of_mem _ hL)
          have hl : ys.length = ks.length := by simpa using hlen
          rw [conditionalTraceWeight, conditionalNext, traceWeight, last_cons]
          by_cases hp : 0 < continuation ks (terminal z) y
          · rw [ih y hr ys hl hp]
            field_simp
          · have hz' : continuation ks (terminal z) y = 0 :=
              le_antisymm (le_of_not_gt hp) (continuation_nonneg ks _ hr ht y)
            have hle := trace_terminal_le ks (terminal z) hr ht y ys hl
            have hm : traceWeight ks y ys * terminal z (ys.getLastD y) = 0 :=
              le_antisymm (by simpa [hz'] using hle) (mul_nonneg (trace_nonneg ks y ys hr) (ht _))
            rw [hz', mul_zero, zero_div, zero_mul, mul_assoc, hm, mul_zero, zero_div]

end FounderARG
