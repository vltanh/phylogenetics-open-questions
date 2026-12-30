module

public import RootBlob.ProcessMove

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

variable {K : Kernel E} {S : ℝ}

theorem Good.upper (h : Good S K) (a b c d : E) :
    K a b c d ≤ 1 - 2 * S / 3 := by
  linarith [h.laws.resolution a b c d, h.entry a c b d, h.entry a d b c]

theorem Good.positive (h : Good S K) (a b c d : E) : 0 < K a b c d :=
  lt_of_lt_of_le (by linarith [h.pos]) (h.entry a b c d)

theorem Good.nonneg (h : Good S K) (a b : E) (w : Weights E) : 0 ≤ slice K a b w :=
  (mul_nonneg (by linarith [h.pos]) (sq_nonneg _)).trans (h.energy a b w)

theorem slice_uniform (x : ℝ) (a b : E) (w : Weights E) :
    slice (fun _ _ _ _ => x) a b w = x * (∑ i, w i) ^ 2 := by
  simp only [slice, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem Good.uniform : Good 1 (fun (_ _ _ _ : E) => 1 / 3) := by
  refine ⟨⟨by intros; rfl, by intros; rfl, by intros; rfl, by intros; norm_num⟩,
    by norm_num, le_rfl, by intros; exact le_rfl, ?_⟩
  intro a b w
  exact (slice_uniform _ a b w).symm.le

variable [DecidableEq E] {z a b : E}

omit [Fintype E] in
section

theorem resolve_laws (z : E) (h : QuartetLaws K) : QuartetLaws (resolve z K) := by
  constructor <;> intro a b c d <;>
    by_cases ha : a = z <;> by_cases hb : b = z <;>
    by_cases hc : c = z <;> by_cases hd : d = z <;>
    norm_num [resolve, ha, hb, hc, hd] <;>
    first | exact h.pair_left _ _ _ _ | exact h.pair_right _ _ _ _ |
            exact h.pair_swap _ _ _ _ | exact h.resolution _ _ _ _

theorem wait_laws (z : E) (s : ℝ) (h : QuartetLaws K) :
    QuartetLaws (waitIn z s K) := by
  have hr := resolve_laws z h
  constructor
  · intro a b c d
    simp only [waitIn]
    rw [h.pair_left a b c d, hr.pair_left a b c d]
  · intro a b c d
    simp only [waitIn]
    rw [h.pair_right a b c d, hr.pair_right a b c d]
  · intro a b c d
    simp only [waitIn]
    rw [h.pair_swap a b c d, hr.pair_swap a b c d]
  · intro a b c d
    simp only [waitIn]
    linear_combination s * h.resolution a b c d + (1 - s) * hr.resolution a b c d

/-- Three lineages in one population give a uniform resolution at every time. -/
theorem wait_triple (z d : E) (s : ℝ) (h : QuartetLaws K) :
    waitIn z s K z z z d = 1 / 3 := by
  have H := (wait_laws z s h).resolution d z z z
  rw [(wait_laws z s h).pair_swap, (wait_laws z s h).pair_right] at H
  linarith

end

/-- Remove the mass at the active position without redistributing it. -/
def erase (z : E) (w : Weights E) : Weights E :=
  fun i => if i = z then 0 else w i

theorem sum_erase (z : E) (w : Weights E) :
    (∑ i, erase z w i) = (∑ i, w i) - w z := by
  rw [eq_sub_iff_add_eq]
  calc
    _ = ∑ i, (erase z w i + if i = z then w i else 0) := by
          simp [Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl fun i _ => by unfold erase; split <;> simp

theorem slice_resolve_away (ha : a ≠ z) (hb : b ≠ z) (K : Kernel E) (w : Weights E) :
    slice (resolve z K) a b w = slice K a b w + (1 - K a b z z) * w z ^ 2 := by
  have hx : (1 - K a b z z) * w z ^ 2 =
      ∑ c : E, ∑ d : E, if c = z then if d = z then (1 - K a b z z) * w z ^ 2 else 0 else 0 := by
    simp
  rw [hx]
  simp only [slice, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hc : c = z <;> by_cases hd : d = z <;> simp [resolve, ha, hb, hc, hd]
  ring

theorem slice_resolve_one (hb : b ≠ z) (K : Kernel E) (w : Weights E) :
    slice (resolve z K) z b w = slice K z b (erase z w) + w z ^ 2 / 3 := by
  have hx : w z ^ 2 / 3 =
      ∑ c : E, ∑ d : E, if c = z then if d = z then w z ^ 2 / 3 else 0 else 0 := by
    simp
  rw [hx]
  simp only [slice, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hc : c = z <;> by_cases hd : d = z <;> simp [resolve, erase, hb, hc, hd]
  ring

theorem slice_resolve_both (z : E) (K : Kernel E) (w : Weights E) :
    slice (resolve z K) z z w =
      1 / 3 * (∑ i, w i) ^ 2 + 2 / 3 * ((∑ i, w i) - w z) ^ 2 := by
  rw [← sum_erase, ← slice_uniform _ z z, ← slice_uniform _ z z]
  simp only [slice, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hc : c = z <;> by_cases hd : d = z <;> simp [resolve, erase, hc, hd]
  ring

omit [DecidableEq E] in
theorem slice_swap (h : QuartetLaws K) (a b : E) (w : Weights E) :
    slice K a b w = slice K b a w := by
  simp only [slice, h.pair_left a b]

/-- `lem:wait` Forced resolution gives a contrast bound and a zero-contrast comparison. -/
theorem resolve_estimates (h : Good S K) (z a b : E) (w : Weights E) :
    0 ≤ slice (resolve z K) a b w ∧
    ((∑ i, w i) = 0 →
      2 / 3 * S * w z ^ 2 ≤ slice (resolve z K) a b w ∧
      (w z = 0 → slice (resolve z K) a b w ≤ slice K a b w)) := by
  have one : ∀ i, i ≠ z →
      0 ≤ slice (resolve z K) z i w ∧
      ((∑ j, w j) = 0 →
        2 / 3 * S * w z ^ 2 ≤ slice (resolve z K) z i w ∧
        (w z = 0 → slice (resolve z K) z i w ≤ slice K z i w)) := by
    intro i hi
    rw [slice_resolve_one hi]
    refine ⟨add_nonneg (h.nonneg _ _ _) (by positivity), fun hw => ⟨?_, ?_⟩⟩
    · have he := h.energy z i (erase z w)
      rw [sum_erase, hw, zero_sub, neg_sq] at he
      linarith [mul_le_mul_of_nonneg_right h.le_one (sq_nonneg (w z))]
    · intro hz
      have h₀ : erase z w = w := by
        funext j
        by_cases hj : j = z <;> simp [erase, hj, hz]
      simp [h₀, hz]
  by_cases ha : a = z
  · subst a
    by_cases hb : b = z
    · subst b
      rw [slice_resolve_both]
      refine ⟨by positivity, fun hw => ?_⟩
      rw [hw, zero_sub, neg_sq]
      refine ⟨?_, fun hz => ?_⟩
      · linarith [mul_le_mul_of_nonneg_right h.le_one (sq_nonneg (w z))]
      · simpa [hz] using h.nonneg z z w
    · exact one b hb
  · by_cases hb : b = z
    · subst b
      rw [slice_swap (resolve_laws z h.laws) a z, slice_swap h.laws a z]
      exact one a ha
    · rw [slice_resolve_away ha hb]
      have hu : 2 / 3 * S ≤ 1 - K a b z z := by linarith [h.upper a b z z]
      have hn : 0 ≤ 2 / 3 * S * w z ^ 2 := by have := h.pos; positivity
      have hl := (mul_le_mul_of_nonneg_right hu (sq_nonneg (w z))).trans
        (le_add_of_nonneg_left (h.nonneg a b w))
      exact ⟨hn.trans hl, fun _ => ⟨hl, fun hz => by simp [hz]⟩⟩

theorem slice_wait (z : E) (s : ℝ) (K : Kernel E) (a b : E) (w : Weights E) :
    slice (waitIn z s K) a b w =
      s * slice K a b w + (1 - s) * slice (resolve z K) a b w := by
  simp only [slice, waitIn, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `lem:wait` An interval multiplies the common lower parameter by its pair survival. -/
theorem Good.wait (h : Good S K) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (z : E) :
    Good (s * S) (waitIn z s K) := by
  refine ⟨wait_laws z s h.laws, mul_pos hs h.pos, (mul_le_of_le_one_left h.pos.le hs').trans h.le_one, ?_, ?_⟩
  · intro a b c d
    have hp : 0 ≤ resolve z K a b c d := by
      unfold resolve
      split_ifs <;> first | exact (h.positive a b c d).le | norm_num
    rw [mul_div_assoc, waitIn]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (h.entry a b c d) hs.le)
      (mul_nonneg (sub_nonneg.mpr hs') hp)
  · intro a b w
    rw [mul_div_assoc, mul_assoc, slice_wait]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (h.energy a b w) hs.le)
      (mul_nonneg (sub_nonneg.mpr hs') (resolve_estimates h z a b w).1)

end RootBlob.Process
