module
public import CalibratedInduced.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open Finset
open scoped Classical

private lemma informative_sum (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (sym : ∀ (σ : Equiv.Perm (Fin 4)) x y z w, P (σ x) (σ y) (σ z) (σ w) = P x y z w) :
    (∑ x, ∑ y, if x = y then 0 else P x x y y - P x y x y) =
      12 * (P 0 0 1 1 - P 0 1 0 1) := by
  calc
    _ = ∑ x : Fin 4, ∑ y : Fin 4, if x = y then 0 else P 0 0 1 1 - P 0 1 0 1 := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      split
      · rfl
      next h =>
        let s := Equiv.swap 0 x
        let σ := s.trans (Equiv.swap (s 1) y)
        have h0 : σ 0 = x := by
          have hn : s 0 ≠ s 1 := s.injective.ne (by decide)
          have e : s 0 = x := Equiv.swap_apply_left _ _
          exact (Equiv.swap_apply_of_ne_of_ne hn (e.symm ▸ h : s 0 ≠ y)).trans e
        have h1 : σ 1 = y := Equiv.swap_apply_left _ _
        exact congrArg₂ (· - ·) (by simpa only [h0,h1] using sym σ 0 0 1 1)
          (by simpa only [h0,h1] using sym σ 0 1 0 1)
    _ = _ := by norm_num [Fin.sum_univ_four]; ring

lemma quartet_clock_sign {a b c d : ℝ} (hab : a = b)
    (hc : c = d ∨ (c ≤ a ∧ d ≤ a)) : 0 ≤ (a - d) * (b - c) := by
  subst b
  rcases hc with rfl|h
  · exact mul_self_nonneg _
  · exact mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)

theorem jc_informative_gap (a b c d h : ℝ)
    (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1)
    (hc : 0 < c ∧ c ≤ 1) (hd : 0 < d ∧ d ≤ 1)
    (hh : 0 ≤ h ∧ h < 1) (hsign : 0 ≤ (a - d) * (b - c)) :
    let K (u : ℝ) (i x : Fin 4) := (if i = x then u else 0) + (1-u)/4
    let closed (x y z w : Fin 4) :=
      ((∑ i, K a i x * K b i y) / 4) * ((∑ j, K c j z * K d j w) / 4)
    let opened (x y z w : Fin 4) :=
      (∑ i, K a i x * K b i y * K c i z * K d i w) / 4
    let gap (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :=
      ∑ x, ∑ y, if x = y then 0 else P x x y y - P x y x y
    gap closed = 3/16 * (a*b*(1-c*d) + c*d*(1-a*b)) + 3/4 * (a*b*c*d) ∧
    gap opened = 3/16 * (a*b*(1-c)*(1-d) + c*d*(1-a)*(1-b) -
      a*c*(1-b)*(1-d) - b*d*(1-a)*(1-c)) ∧
    gap opened = 3/16 * ((a-d)*(b-c)) ∧
    0 < (1-h) * gap closed + h * gap opened := by
  intro K closed opened gap
  have ke (σ : Equiv.Perm (Fin 4)) (u : ℝ) (i x : Fin 4) : K u (σ i) (σ x) = K u i x := by
    simp [K]
  have ce (σ : Equiv.Perm (Fin 4)) (x y z w : Fin 4) :
      closed (σ x) (σ y) (σ z) (σ w) = closed x y z w := by
    unfold closed
    rw [← Equiv.sum_comp σ (fun i => K a i (σ x) * K b i (σ y)),
      ← Equiv.sum_comp σ (fun j => K c j (σ z) * K d j (σ w))]
    simp only [ke]
  have oe (σ : Equiv.Perm (Fin 4)) (x y z w : Fin 4) :
      opened (σ x) (σ y) (σ z) (σ w) = opened x y z w := by
    unfold opened
    rw [← Equiv.sum_comp σ (fun i => K a i (σ x) * K b i (σ y) * K c i (σ z) * K d i (σ w))]
    simp only [ke]
  have cg : gap closed = 3/16 * (a*b*(1-c*d) + c*d*(1-a*b)) + 3/4 * (a*b*c*d) := by
    refine (informative_sum closed ce).trans ?_
    norm_num [closed,K,Fin.sum_univ_four]
    ring
  have og : gap opened = 3/16 * ((a-d)*(b-c)) := by
    refine (informative_sum opened oe).trans ?_
    norm_num [opened,K,Fin.sum_univ_four]
    ring
  refine ⟨cg,by rw [og]; ring,og,?_⟩
  rw [cg,og]
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  obtain ⟨hc,hc'⟩ := hc
  obtain ⟨hd,hd'⟩ := hd
  obtain ⟨hh,hh'⟩ := hh
  have hab : 0 ≤ 1 - a*b := by nlinarith [mul_le_mul_of_nonneg_right ha' hb.le]
  have hcd : 0 ≤ 1 - c*d := by nlinarith [mul_le_mul_of_nonneg_right hc' hd.le]
  have hclose : 0 < 1-h := sub_pos.mpr hh'
  positivity

theorem quartet_mixture (p w common signal : Quartet → ℝ) (truth : Quartet) (t : ℝ)
    (ht : 0 < t) (hsym : ∀ i j, common i = common j)
    (hmix : ∀ r, p r * w r = common r + t * signal r)
    (hgap : ∀ r, r ≠ truth → signal r < signal truth) :
    ∀ q, q ≠ truth → quartetScore p w truth < quartetScore p w q := by
  have form (q : Quartet) :
      quartetScore p w q = (∑ r, p r * w r * (3/2)) - p q * w q / 2 := by
    calc
      _ = ∑ r, (p r * w r * (3/2) - if r = q then p r * w r / 2 else 0) := by
        unfold quartetScore
        refine sum_congr rfl fun r _ => ?_
        split <;> ring
      _ = _ := by rw [sum_sub_distrib]; simp
  intro q hq
  rw [form,form,hmix truth,hmix q,hsym q truth]
  linarith only [mul_lt_mul_of_pos_left (hgap q hq) ht]

end CalibratedInduced
