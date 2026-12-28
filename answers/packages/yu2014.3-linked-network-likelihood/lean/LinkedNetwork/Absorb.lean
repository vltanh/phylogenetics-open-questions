module

public import LinkedNetwork.Lineages
public import LinkedNetwork.Law

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b : ℕ} {D : Scheme n b} {S : State n} {i : Fin n}

lemma rate_nonneg (D : Scheme n b) (e : Event n b) : 0 ≤ rate D e := by
  rcases e with _ | (⟨j,k⟩ | (⟨j,g⟩ | ⟨j,a⟩))
  · exact D.positive.le
  · exact zero_le_one
  · exact D.valid g
  · exact div_nonneg D.positive.le (by norm_num : (0:ℝ) ≤ 4)

lemma clock_ge (D : Scheme n b) : D.refresh ≤ clock D :=
  single_le_sum (f := rate D) (fun e _ => rate_nonneg D e) (mem_univ (Sum.inl () : Event n b))

lemma clock_pos (D : Scheme n b) : 0 < clock D := D.positive.trans_le (clock_ge D)

lemma jump_law (D : Scheme n b) (f : Place → Prop) : Law (jump D f) :=
  draw_law (rate_nonneg D) (clock_pos D) _

lemma root_law (D : Scheme n b) : Law (root D) := jump_law _ _

lemma hazard_pos (D : Scheme n b) : 0 < hazard D := div_pos D.positive (clock_pos D)

lemma survival_nonneg (D : Scheme n b) : 0 ≤ 1-hazard D :=
  sub_nonneg.mpr ((div_le_one (clock_pos D)).mpr (clock_ge D))

lemma live_range (i : Fin n) (S : State n) : liveBit i S ∈ Set.Icc (0:ℝ) 1 := by
  unfold liveBit
  split <;> simp

/-- `lem:final` Every proposal preserves both the base and inactive flag of a resolved token. -/
theorem Proof.final_base {n b : ℕ} (D : Scheme n b) (S : State n)
    (f : Place → Prop) (e : Event n b) (i : Fin n) (hi : S.live i = false) :
    (event D f e S).live i = false ∧ (event D f e S).bases i = S.bases i := by
  rcases e with _ | (⟨j,k⟩ | (⟨j,g⟩ | ⟨j,a⟩))
  · exact ⟨hi, rfl⟩
  · simp only [event]
    split <;> exact ⟨hi,rfl⟩
  · simp only [event]
    split <;> exact ⟨hi,rfl⟩
  · simp only [event]
    split
    · simp [fill, hi]
    · exact ⟨hi,rfl⟩

lemma mark_clears {j : Fin n} (h : anchor D S j ∧ segment D S j i) (a : Letter) :
    liveBit i (event D (fun _ => True) (mark b j a) S) = 0 := by
  simp only [mark, event, h.1, and_self, ite_true, liveBit, fill, h.2, Bool.false_eq_true,
    ite_false]

/-- `thm:survival` A live token is cleared in one ancestral step with probability at least the refresh hazard. -/
theorem Proof.survival {n b : ℕ} (D : Scheme n b) (i : Fin n) (S : State n) :
    root D (liveBit i) S ≤ (1-hazard D) * liveBit i S := by
  cases hi : S.live i with
  | false =>
    have h := fun e => (Proof.final_base D S (fun _ => True) e i hi).1
    simp [root, jump, draw, liveBit, h, hi]
  | true =>
    obtain ⟨j,hj⟩ := (Proof.representatives D S i).2.exists
    let f (e : Event n b) := rate D e * (1-liveBit i (event D (fun _ => True) e S))
    have h : D.refresh ≤ ∑ e, f e := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (subset_univ (univ.image (mark b j)))
        (fun e _ _ => mul_nonneg (rate_nonneg D e) (sub_nonneg.mpr (live_range i _).2)))
      rw [sum_image (show Set.InjOn (mark b j) ↑(univ : Finset Letter) from by
        intro a _ c _ h
        simpa [mark] using h)]
      have he : ∀ a : Letter, f (mark b j a) = D.refresh/4 := by
        intro a
        dsimp only [f]
        rw [mark_clears hj, sub_zero, mul_one]
        rfl
      change D.refresh ≤ ∑ a : Letter, f (mark b j a)
      simp only [he, sum_const, card_univ, Letter, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      linarith
    simp only [f, mul_sub, mul_one, sum_sub_distrib] at h
    rw [show liveBit i S = 1 from by simp [liveBit,hi], mul_one, hazard,
      one_sub_div (clock_pos D).ne']
    apply div_le_div_of_nonneg_right _ (clock_pos D).le
    unfold clock
    linarith

end
end LinkedNetwork
