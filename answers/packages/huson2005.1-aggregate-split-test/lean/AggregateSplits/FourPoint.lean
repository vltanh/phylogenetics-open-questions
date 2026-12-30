module

public import AggregateSplits.SiteDefs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem decisive {T : Type*} (s : T → Bool) (a b c d : T)
    (h : cutCost s a c + cutCost s b d < cutCost s a b + cutCost s c d) :
    s a = s c ∧ s b = s d ∧ s a ≠ s b := by
  unfold cutCost at h
  cases ha : s a <;> cases hb : s b <;> cases hc : s c <;> cases hd : s d <;>
    norm_num [ha,hb,hc,hd] at h <;> simp

theorem incompatible_witness {T : Type*} (f g : T → Bool) (a b c d : T)
    (hf : f a = f c ∧ f b = f d ∧ f a ≠ f b)
    (hg : g a = g d ∧ g b = g c ∧ g a ≠ g b) (x y : Bool) :
    ∃ e, f e = x ∧ g e = y := by
  have hb {u v : Bool} (h : u ≠ v) (z : Bool) : u=z ∨ v=z := by
    cases u <;> cases v <;> cases z <;> simp_all
  rcases hb hf.2.2 x with hx|hx <;> rcases hb hg.2.2 y with hy|hy
  · exact ⟨a,hx,hy⟩
  · exact ⟨c,hf.1.symm.trans hx,hg.2.1.symm.trans hy⟩
  · exact ⟨d,hf.2.1.symm.trans hx,hg.1.symm.trans hy⟩
  · exact ⟨b,hx,hy⟩

theorem positive_component {J : Type*} [Fintype J] (b : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    (A B : J → ℝ) (h : (∑ j, b j * B j) < ∑ j, b j * A j) :
    ∃ j, 0 < b j ∧ B j < A j := by
  by_contra! he
  apply h.not_ge
  refine sum_le_sum fun j _ => ?_
  rcases (hb j).eq_or_lt with hz|hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (he _ hp) hp.le

theorem tree_four_point {T J : Type*} [Fintype J] (s : J → T → Bool) (b : J → ℝ)
    (h : compatibleSupport s b) (a u c d : T) :
    gap (quartet a u c d) (splitDistances s b) ≤ 0 := by
  by_contra! he
  change 0 < ((splitDistances s b (a,u) + splitDistances s b (c,d)) -
    max (splitDistances s b (a,c) + splitDistances s b (u,d))
      (splitDistances s b (a,d) + splitDistances s b (u,c))) at he
  obtain ⟨hx,hy⟩ := max_lt_iff.mp (sub_pos.mp he)
  simp only [splitDistances, ← sum_add_distrib, ← mul_add] at hx hy
  obtain ⟨i,hi,hf⟩ := positive_component b h.1 _ _ hx
  obtain ⟨j,hj,hg⟩ := positive_component b h.1 _ _ hy
  obtain ⟨x,y,hc⟩ := h.2 i hi j hj
  have heq : cutCost (s j) c d = cutCost (s j) d c := by simp [cutCost,eq_comm]
  rw [heq] at hg
  obtain ⟨e,ex,ey⟩ := incompatible_witness (s i) (s j) a u c d
    (decisive _ _ _ _ _ hf) (decisive _ _ _ _ _ hg) x y
  exact (hc e).elim (fun h => h ex) (fun h => h ey)

omit [Fintype E] [DecidableEq E] in
theorem gap_lipschitz (I : Fin 6 → E) (x y : E → ℝ) :
    gap I x - gap I y ≤ ∑ i, |x (I i) - y (I i)| := by
  have h (i : Fin 6) : x (I i) - y (I i) ≤ |x (I i)-y (I i)| := le_abs_self _
  have h' (i : Fin 6) : y (I i) - x (I i) ≤ |x (I i)-y (I i)| := by rw [abs_sub_comm]; exact le_abs_self _
  rw [Fin.sum_univ_six]
  unfold gap
  rcases le_total (y (I 2)+y (I 3)) (y (I 4)+y (I 5)) with ha|ha
  · rw [max_eq_right ha]
    linarith only [h 0,h 1,h' 4,h' 5, abs_nonneg (x (I 2)-y (I 2)), abs_nonneg (x (I 3)-y (I 3)),
      le_max_right (x (I 2)+x (I 3)) (x (I 4)+x (I 5))]
  · rw [max_eq_left ha]
    linarith only [h 0,h 1,h' 2,h' 3, abs_nonneg (x (I 4)-y (I 4)), abs_nonneg (x (I 5)-y (I 5)),
      le_max_left (x (I 2)+x (I 3)) (x (I 4)+x (I 5))]

end AggregateSplits
