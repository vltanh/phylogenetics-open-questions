import CorrelatedConcordance.Main

set_option autoImplicit false

namespace CorrelatedConcordance

theorem inc_cons_zero (n : ℕ) (c : ℕ → ℕ) :
    inc (consCount n c) 0 = consCount (n + 1) c := by
  funext k
  cases k <;> simp [inc, consCount, Function.update_apply]

theorem inc_cons_succ (n : ℕ) (c : ℕ → ℕ) (j : ℕ) :
    inc (consCount n c) (j + 1) = consCount n (inc c j) := by
  funext k
  cases k with
  | zero => simp [inc, consCount, Function.update_apply]
  | succ k => simp [inc, consCount, Function.update_apply]

theorem histories_scale {ι : Type*} [DecidableEq ι]
    (fs : List (TaggedFactor ι)) (a : ℝ) (h : (ι → ℕ) → ℝ) :
    histories fs (fun c => a * h c) = fun c => a * histories fs h c := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      funext c
      simp only [histories, List.foldr_cons, historyStep]
      change f.copyWeight * histories fs (fun d => a * h d) c +
          f.drawWeight * histories fs (fun d => a * h d) (inc c f.tag) = _
      rw [ih]
      simp only [histories]
      ring

theorem histories_shift (fs : List (TaggedFactor ℕ)) (h : (ℕ → ℕ) → ℝ)
    (n : ℕ) (c : ℕ → ℕ) :
    histories (fs.map shiftTag) h (consCount n c) =
      histories fs (fun d => h (consCount n d)) c := by
  induction fs generalizing c with
  | nil => rfl
  | cons f fs ih =>
      simp only [List.map_cons, histories, List.foldr_cons, historyStep, shiftTag]
      rw [inc_cons_succ]
      change f.copyWeight * histories (fs.map shiftTag) h (consCount n c) +
          f.drawWeight * histories (fs.map shiftTag) h (consCount n (inc c f.tag)) = _
      rw [ih, ih]
      rfl

theorem histories_one_group (fs : List Factor) (h : (ℕ → ℕ) → ℝ)
    (n : ℕ) (c : ℕ → ℕ) :
    histories (fs.map atZero) h (consCount n c) =
      choices fs (fun k => h (consCount (n + k) c)) := by
  induction fs generalizing n with
  | nil => simp [histories, choices]
  | cons f fs ih =>
      rcases f with ⟨a, b⟩
      simp only [List.map_cons, histories, List.foldr_cons, historyStep, atZero, choices]
      rw [inc_cons_zero]
      change a * histories (fs.map atZero) h (consCount n c) +
          b * histories (fs.map atZero) h (consCount (n + 1) c) = _
      rw [ih, ih]
      have hn : (fun k => h (consCount (n + 1 + k) c)) =
          (fun k => h (consCount (n + (k + 1)) c)) := by
        funext k
        congr 2
        omega
      rw [hn]

theorem terminal_product (bs : List Block) (f : ℕ → ℝ) (c : ℕ → ℕ) :
    terminal bs f c = numerator bs c * f (totalCount bs.length c) := by
  induction bs generalizing f c with
  | nil => simp [terminal, numerator, totalCount]
  | cons b bs ih =>
      simp only [terminal, numerator, List.length_cons, totalCount, ih]
      ring

theorem grouped_histories_bridge (bs : List Block) (f : ℕ → ℝ) :
    histories (groupedTagged bs) (terminal bs f) (fun _ => 0) =
      blockHistories bs f := by
  induction bs generalizing f with
  | nil => simp [groupedTagged, histories, terminal, blockHistories]
  | cons b bs ih =>
      have hz : (fun _ : ℕ => 0) = consCount 0 (fun _ => 0) := by
        funext k
        cases k <;> rfl
      change histories (b.factors.map atZero ++ (groupedTagged bs).map shiftTag)
        (terminal (b :: bs) f) (fun _ => 0) = _
      rw [show histories (b.factors.map atZero ++ (groupedTagged bs).map shiftTag)
          (terminal (b :: bs) f) =
          histories (b.factors.map atZero)
            (histories ((groupedTagged bs).map shiftTag) (terminal (b :: bs) f)) by
        simp only [histories, List.foldr_append]]
      rw [hz, histories_one_group]
      simp only [Nat.zero_add, blockHistories]
      apply congrArg (choices b.factors)
      funext k
      rw [histories_shift]
      have ht : (fun d => terminal (b :: bs) f (consCount k d)) =
          (fun d => rising b.alpha k * terminal bs (fun j => f (k + j)) d) := by
        funext d
        rfl
      rw [ht, histories_scale]
      change rising b.alpha k * histories (groupedTagged bs)
        (terminal bs (fun j => f (k + j))) (fun _ => 0) = _
      rw [ih]

/-- Complete bridge from chronologically ordered actual tagged choices to the
collapsed algorithm. hgroup certifies only a permutation of the input factors;
no probability, moment, or desired score identity is assumed. -/
theorem chronological_compression (fs : List (TaggedFactor ℕ)) (bs : List Block)
    (hgroup : fs.Perm (groupedTagged bs)) (A : ℝ) :
    histories fs (fun c => numerator bs c / rising A (totalCount bs.length c))
        (fun _ => 0) = weight (compiled bs) (fun n => 1 / rising A n) := by
  have ht : (fun c => numerator bs c / rising A (totalCount bs.length c)) =
      terminal bs (fun n => 1 / rising A n) := by
    funext c
    rw [terminal_product]
    ring
  rw [ht, histories_permutation hgroup, grouped_histories_bridge,
    block_histories_compression]

end CorrelatedConcordance
