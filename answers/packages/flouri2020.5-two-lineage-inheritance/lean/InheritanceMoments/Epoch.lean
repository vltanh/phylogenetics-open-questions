module

public import InheritanceMoments.EpochDefs

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem wait_mode {L g : ℝ} (h : g < L) (a t : ℝ) :
    waitIntegral L t (fun x => a * Real.exp (-g*x)) =
      a * (Real.exp (-g*t) - Real.exp (-L*t)) / (L-g) := by
  have he (x : ℝ) :
      Real.exp (-L*x) * (a * Real.exp (-g*(t-x))) =
        (a * Real.exp (-g*t)) * Real.exp ((g-L)*x) := by
    rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  unfold waitIntegral
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.exp (sub_ne_zero.mpr h.ne),
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  have hr : Real.exp (-L*t) = Real.exp (-g*t) * Real.exp ((g-L)*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hr, show g-L = -(L-g) by ring, inv_neg]
  ring

theorem root_mode {L : ℝ} (h : 0 < L) (r a : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-L*u) * (r*a)) = r*a/L := by
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos h)]
  simp
  ring

theorem evaluate_append (x y : Modes) (t : ℝ) :
    evaluate (x ++ y) t = evaluate x t + evaluate y t := by
  simp [evaluate]

theorem evaluate_cons (g a : ℝ) (z : Modes) (t : ℝ) :
    evaluate ((g,a) :: z) t = a * Real.exp (-g*t) + evaluate z t := by
  simp [evaluate]

theorem evaluate_continuous (z : Modes) : Continuous (evaluate z) := by
  induction z with
  | nil => exact continuous_const
  | cons a z ih =>
    obtain ⟨g,w⟩ := a
    rw [show evaluate ((g,w)::z) = fun t => w * Real.exp (-g*t) + evaluate z t from
      funext (evaluate_cons g w z)]
    fun_prop

theorem evaluate_flat {I : Type*} (l : List I) (f : I → Modes) (t : ℝ) :
    evaluate (l.flatMap f) t = (l.map fun i => evaluate (f i) t).sum := by
  induction l with
  | nil => simp [evaluate]
  | cons i l ih => simp [evaluate_append, ih]

theorem wait_add (L t : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    waitIntegral L t (fun x => f x + g x) = waitIntegral L t f + waitIntegral L t g := by
  simp only [waitIntegral, mul_add]
  exact intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem lift_modes (L r t : ℝ) (z : Modes) (hz : ∀ a ∈ z, a.1 < L) :
    evaluate (z.flatMap (liftMode L r)) t = r * waitIntegral L t (evaluate z) := by
  induction z with
  | nil => simp [evaluate, waitIntegral]
  | cons a z ih =>
    obtain ⟨g,w⟩ := a
    have hg : g < L := hz (g,w) List.mem_cons_self
    have hz' : ∀ a ∈ z, a.1 < L := fun a ha => hz a (List.mem_cons_of_mem _ ha)
    rw [List.flatMap_cons, evaluate_append, ih hz',
      show evaluate ((g,w)::z) = fun x => w * Real.exp (-g*x) + evaluate z x from
        funext (evaluate_cons g w z),
      wait_add L t (by fun_prop) (evaluate_continuous z), wait_mode hg]
    simp [liftMode, evaluate]
    ring

theorem spectral_bound {S : Type*} (E : Epoch S) (h : descending E)
    (n : ℕ) (s : S) : ∀ a ∈ spectrum E n s, a.1 ≤ E.loss s := by
  induction n generalizing s with
  | zero => simp [spectrum]
  | succ n ih =>
    intro a ha
    rw [spectrum, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_rfl
    obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp ha
    have hl := (ih e.2 z hz).trans (h s e he).le
    simp only [liftMode, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hl
    · exact le_rfl

theorem spectrum_exact {S : Type*} (E : Epoch S) (h : descending E)
    (n : ℕ) (s : S) (t : ℝ) :
    evaluate (spectrum E n s) t = firstMerger E n s t := by
  induction n generalizing s t with
  | zero => simp [spectrum, evaluate, firstMerger]
  | succ n ih =>
    rw [spectrum, evaluate_cons, evaluate_flat, firstMerger]
    congr 2
    apply List.map_congr_left
    intro e he
    have hb : ∀ a ∈ spectrum E n e.2, a.1 < E.loss s :=
      fun a ha => (spectral_bound E h n e.2 a ha).trans_lt (h s e he)
    rw [lift_modes _ _ _ _ hb, funext (ih e.2)]

theorem one_merge_drop {r δ δ' z : ℝ} (hr : 0 < r) (hd : δ' ≤ δ) :
    z + δ' < r + z + δ := by linarith

end

end InheritanceMoments
