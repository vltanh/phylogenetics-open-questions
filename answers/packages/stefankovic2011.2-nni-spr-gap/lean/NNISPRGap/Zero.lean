module

public import NNISPRGap.Convolution

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

open scoped Classical

private theorem zero_edge {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    (i : E) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (3/4)) (g : Report E X) (x : X) :
    (1-p) * site (fun z => g (Function.update z i 0)) a x ≤
      site g (Function.update a i p) x := by
  let test (z : E → Letter) : ℝ := if g z = x then 1 else 0
  calc
    _ = ∑ z, massAt a z * (change p 0 * test (Function.update z i 0)) := by
      rw [site, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp [change, test, mul_ite, mul_comm]
    _ ≤ ∑ z, massAt a z * ∑ t, change p t * test (Function.update z i t) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((assignment_law ha).1 z)
      exact single_le_sum (fun t _ => mul_nonneg ((change_valid hp).1.1 t)
        (show 0 ≤ test (Function.update z i t) from ite_nonneg zero_le_one le_rfl)) (mem_univ 0)
    _ = _ := by
      rw [change_edge ha]
      simp [test, site, mul_ite]

private theorem zero_block {E X : Type} [Fintype E] {b c : E → ℝ} (hb : legal b)
    (hc : legal c) (g : Report E X) (x : X) (B : Finset E) (h : ∀ e ∉ B, b e = c e) :
    (∏ e ∈ B, (1-b e)) * site (g ∘ zeroOn B) c x ≤ site g b x := by
  induction B using Finset.induction_on generalizing b g with
  | empty =>
    have heq : b = c := funext fun e => h e (by simp)
    have hz : zeroOn (∅ : Finset E) = id := by
      funext z e
      simp [zeroOn]
    simp [heq, hz]
  | @insert i B hi ih =>
    let b' := Function.update b i (c i)
    let g' (z : E → Letter) := g (Function.update z i 0)
    have hb' : legal b' := by
      intro e
      by_cases he : e = i
      · subst e
        simpa only [b', Function.update_self] using hc i
      · simpa only [b', Function.update_of_ne he] using hb e
    have heq (e : E) (he : e ∉ B) : b' e = c e := by
      by_cases hei : e = i
      · subst e
        exact Function.update_self _ _ _
      · rw [show b' e = b e from Function.update_of_ne hei _ _]
        exact h e (by simp [hei, he])
    have hz : g' ∘ zeroOn B = g ∘ zeroOn (insert i B) := by
      funext z
      apply congrArg g
      funext e
      by_cases he : e = i
      · subst e
        simp [zeroOn]
      · simp [zeroOn, he]
    have hprod : (∏ e ∈ B, (1-b' e)) = ∏ e ∈ B, (1-b e) := by
      refine prod_congr rfl fun e he => ?_
      have hei : e ≠ i := fun h => hi (h ▸ he)
      simp [b', hei]
    have hstep := ih hb' g' heq
    rw [hz, hprod] at hstep
    rw [prod_insert hi, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hstep (by linarith only [(hb i).2] : 0 ≤ 1-b i)).trans ?_
    simpa only [b', Function.update_idem, Function.update_eq_self] using zero_edge hb' i (hb i) g x

theorem zero_bound {E X : Type} [Fintype E] {b c : E → ℝ} (hb : legal b) (hc : legal c)
    (g : Report E X) (x : X) (B : Finset E) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ e ∉ B, ∀ t, r * change (c e) t ≤ change (b e) t) :
    (∏ e ∈ B, (1-b e)) * r^Fintype.card E * site (g ∘ zeroOn B) c x ≤ site g b x := by
  let c' (e : E) := if e ∈ B then c e else b e
  have hc' : legal c' := by
    intro e
    unfold c'
    split
    · exact hc e
    · exact hb e
  have hcomp (e : E) (t : Letter) : r * change (c e) t ≤ change (c' e) t := by
    unfold c'
    split
    · exact mul_le_of_le_one_left ((change_valid (hc e)).1.1 t) hr.2
    · rename_i he
      exact h e he t
  have hprod : 0 ≤ ∏ e ∈ B, (1-b e) :=
    prod_nonneg fun e _ => by linarith only [(hb e).2]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (compare_site hc _ x hr.1 hcomp) hprod).trans ?_
  exact zero_block hb hc' g x B fun e he => by simp [c', he]

end NNISPRGap
