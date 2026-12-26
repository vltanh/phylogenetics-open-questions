module
public import ParsimonyTies.Priority
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

variable {C : Finset (Graph n)} {D F Z : Rule n r k}

theorem shift_risk (D Z : Rule n r k) (ε : ℝ) (T : Graph n) (p : Parameters n) :
    correct (shifted D Z ε) T p = correct D T p + ε * correct Z T p := by
  unfold correct shifted
  simp only [mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem small_step {I : Type} [Fintype I] (d z : I → ℝ)
    (pos : ∀ i, 0 ≤ d i) (ok : ∀ i, d i = 0 → 0 ≤ z i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 ≤ d i + ε * z i ∧ (0 < d i → 0 < d i + ε * z i) := by
  let f (i : I) := if z i < 0 then d i / (-2*z i) else 1
  have fp (i) : 0 < f i := by
    unfold f
    split
    next h =>
      exact div_pos ((pos i).lt_of_ne fun e => h.not_ge (ok i e.symm)) (by linarith)
    exact zero_lt_one
  let S := insert 1 (univ.image f)
  obtain ⟨ε,mem,least⟩ := exists_min_image S id (insert_nonempty _ _)
  have ep : 0 < ε := by
    rcases mem_insert.mp mem with rfl|m
    · exact zero_lt_one
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact fp i
  refine ⟨ε,ep,fun i => ?_⟩
  rcases lt_or_ge (z i) 0 with h|h
  · have le : ε ≤ f i := least _ (mem_insert_of_mem (mem_image_of_mem f (mem_univ i)))
    rw [show f i = _ from ite_eq_left h] at le
    have b := (le_div_iff₀ (show 0 < -2*z i by linarith)).mp le
    have : 0 < d i + ε * z i := by nlinarith [mul_neg_of_pos_of_neg ep h]
    exact ⟨this.le,fun _ => this⟩
  have good := mul_nonneg ep.le h
  exact ⟨add_nonneg (pos i) good,fun e => add_pos_of_pos_of_nonneg e good⟩

theorem feasible_direction (h : stochastic C D) (z : direction C D Z) :
    ∃ ε : ℝ, 0 < ε ∧ stochastic C (shifted D Z ε) ∧
      (∀ x T, 0 < D x T → 0 < shifted D Z ε x T) := by
  let S := DataSet n r k × Graph n
  obtain ⟨ε,hε,good⟩ := small_step (I := S) (fun y => D y.1 y.2) (fun y => Z y.1 y.2)
    (fun y => h.1 _ _) (fun y => z.2.2 _ _)
  refine ⟨ε,hε,⟨fun x T => (good (x,T)).1,?_,?_⟩,fun x T => (good (x,T)).2⟩
  · intro x T e
    simp only [shifted,h.2.1 x T e,z.1 x T e,mul_zero,add_zero]
  intro x
  simp only [shifted,sum_add_distrib,← mul_sum,h.2.2,z.2.1,mul_zero,add_zero]

theorem criterion (C : Finset (Graph n)) (D : Rule n r k) (h : stochastic C D) :
    ¬ admissible C D ↔ ∃ Z, direction C D Z ∧ improves C Z := by
  constructor
  · intro fail
    unfold admissible at fail
    push Not at fail
    obtain ⟨F,hf,dom,T,ht,p,hp,ne⟩ := fail
    let Z : Rule n r k := fun x T => F x T - D x T
    have diff (U) (q) : correct Z U q = correct F U q - correct D U q := by
      simp only [correct,Z,mul_sub,sum_sub_distrib]
    refine ⟨Z,⟨?_,?_,?_⟩,?_,T,ht,p,hp,?_⟩
    · intro x U bad
      simp [Z,hf.2.1 x U bad,h.2.1 x U bad]
    · intro x
      simp only [Z,sum_sub_distrib,hf.2.2,h.2.2,sub_self]
    · intro x U zero
      simpa only [Z,zero,sub_zero] using hf.1 x U
    · intro U hu q hq
      exact (diff U q).symm ▸ sub_nonneg.mpr (dom U hu q hq)
    rw [diff]
    exact sub_pos.mpr ((dom T ht p hp).lt_of_ne ne.symm)
  rintro ⟨Z,z,weak,T,ht,p,hp,win⟩ hD
  obtain ⟨ε,ep,st,_⟩ := feasible_direction h z
  have eq := hD _ st (fun U hu q hq => by
    rw [shift_risk]
    exact le_add_of_nonneg_right (mul_nonneg ep.le (weak U hu q hq))) T ht p hp
  rw [shift_risk] at eq
  linarith [mul_pos ep win]

theorem monotone_failure (h : stochastic C D) (g : stochastic C F)
    (inc : ∀ x T, 0 < D x T → 0 < F x T) (bad : ¬ admissible C D) :
    ¬ admissible C F := by
  obtain ⟨Z,z,win⟩ := (criterion _ _ h).mp bad
  refine (criterion _ _ g).mpr ⟨Z,⟨z.1,z.2.1,fun x T zero => z.2.2 x T ?_⟩,win⟩
  exact le_antisymm (le_of_not_gt fun e => (inc x T e).ne' zero) (h.1 x T)

end ParsimonyTies
