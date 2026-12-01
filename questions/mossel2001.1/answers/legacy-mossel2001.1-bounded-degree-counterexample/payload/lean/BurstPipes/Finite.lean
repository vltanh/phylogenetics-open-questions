import BurstPipes.Defs

/-!
Finite probability and Hellinger inequalities. All inputs are explicit masses;
there are no measure-theoretic or probabilistic assumptions hidden in an axiom.
-/

namespace BurstPipes

open scoped BigOperators

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

@[ext] theorem Law.ext_mass (p q : Law A) (h : ∀ x, p.mass x = q.mass x) : p = q := by
  cases p with
  | mk pm pn pt =>
    cases q with
    | mk qm qn qt =>
      have hm : pm = qm := funext h
      cases hm
      rfl

theorem l1_nonneg (p q : Law A) : 0 ≤ l1 p q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem tv_nonneg (p q : Law A) : 0 ≤ tv p q :=
  div_nonneg (l1_nonneg p q) (by norm_num)

theorem hsq_nonneg (p q : Law A) : 0 ≤ hsq p q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem affinity_nonneg (p q : Law A) : 0 ≤ affinity p q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem affinity_le_one (p q : Law A) : affinity p q ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (p.mass x)) (fun x => Real.sqrt (q.mass x))
  have hp : ∑ x, (Real.sqrt (p.mass x)) ^ 2 = 1 := by
    simp only [Real.sq_sqrt (p.nonneg _), p.total]
  have hq : ∑ x, (Real.sqrt (q.mass x)) ^ 2 = 1 := by
    simp only [Real.sq_sqrt (q.nonneg _), q.total]
  rw [hp, hq] at h
  change affinity p q ^ 2 ≤ 1 * 1 at h
  nlinarith [sq_nonneg (affinity p q - 1)]

theorem hsq_affinity (p q : Law A) : hsq p q = 2 - 2 * affinity p q := by
  have he : ∀ x, (Real.sqrt (p.mass x) - Real.sqrt (q.mass x)) ^ 2 =
      p.mass x + q.mass x - 2 * (Real.sqrt (p.mass x) * Real.sqrt (q.mass x)) := by
    intro x
    nlinarith [Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x)]
  simp only [hsq, he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, p.total, q.total, affinity]
  ring

/-- Lemma 2.1(a): squared L1 is at most four times squared Hellinger. -/
theorem l1_sq_le_four_hsq (p q : Law A) : l1 p q ^ 2 ≤ 4 * hsq p q := by
  let f : A → ℝ := fun x => |Real.sqrt (p.mass x) - Real.sqrt (q.mass x)|
  let g : A → ℝ := fun x => Real.sqrt (p.mass x) + Real.sqrt (q.mass x)
  have he : ∀ x, |p.mass x - q.mass x| = f x * g x := by
    intro x
    have h : p.mass x - q.mass x =
        (Real.sqrt (p.mass x) - Real.sqrt (q.mass x)) *
          (Real.sqrt (p.mass x) + Real.sqrt (q.mass x)) := by
      nlinarith [Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x)]
    rw [h, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hf : ∑ x, f x ^ 2 = hsq p q := by simp [f, hsq, sq_abs]
  have hg : ∑ x, g x ^ 2 = 2 + 2 * affinity p q := by
    have hx : ∀ x, g x ^ 2 = p.mass x + q.mass x +
        2 * (Real.sqrt (p.mass x) * Real.sqrt (q.mass x)) := by
      intro x
      dsimp [g]
      nlinarith [Real.sq_sqrt (p.nonneg x), Real.sq_sqrt (q.nonneg x)]
    simp only [hx, Finset.sum_add_distrib, ← Finset.mul_sum, p.total, q.total, affinity]
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hl : l1 p q = ∑ x, f x * g x := by simp only [l1, he]
  rw [← hl, hf, hg] at hc
  calc
    _ ≤ hsq p q * (2 + 2 * affinity p q) := hc
    _ ≤ hsq p q * 4 := mul_le_mul_of_nonneg_left
      (by linarith [affinity_le_one p q]) (hsq_nonneg p q)
    _ = _ := by ring

theorem affinity_tensor (p q : Law A) (r s : Law B) :
    affinity (tensor p r) (tensor q s) = affinity p q * affinity r s := by
  have hterm : ∀ x : A × B,
      Real.sqrt ((tensor p r).mass x) * Real.sqrt ((tensor q s).mass x) =
        (Real.sqrt (p.mass x.1) * Real.sqrt (q.mass x.1)) *
        (Real.sqrt (r.mass x.2) * Real.sqrt (s.mass x.2)) := by
    intro x
    simp only [tensor, Real.sqrt_mul (p.nonneg _), Real.sqrt_mul (q.nonneg _)]
    ring
  simp only [affinity, hterm, Fintype.sum_prod_type, ← Finset.mul_sum,
    ← Finset.sum_mul]

/-- Lemma 2.1(b): tensorization of squared Hellinger. -/
theorem hsq_tensor_le (p q : Law A) (r s : Law B) :
    hsq (tensor p r) (tensor q s) ≤ hsq p q + hsq r s := by
  rw [hsq_affinity, affinity_tensor, hsq_affinity, hsq_affinity]
  have h := mul_nonneg (sub_nonneg.mpr (affinity_le_one p q))
    (sub_nonneg.mpr (affinity_le_one r s))
  nlinarith

theorem l1_triangle (p q r : Law A) : l1 p r ≤ l1 p q + l1 q r := by
  rw [l1, l1, l1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => by
    simpa only [sub_add_sub_cancel] using abs_add_le (p.mass x - q.mass x) (q.mass x - r.mass x)

theorem l1_comm (p q : Law A) : l1 p q = l1 q p := by
  unfold l1
  exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

/-- Lemma 2.1(d): stochastic processing cannot increase total variation. -/
theorem tv_kernel_le (p q : Law A) (K : A → Law B) :
    tv (mix p K) (mix q K) ≤ tv p q := by
  have he : ∀ y, (mix p K).mass y - (mix q K).mass y =
      ∑ x, (p.mass x - q.mass x) * (K x).mass y := by
    intro y
    simp only [mix, sub_mul, Finset.sum_sub_distrib]
  have h : l1 (mix p K) (mix q K) ≤ l1 p q := by
    calc
      _ ≤ ∑ y, ∑ x, |p.mass x - q.mass x| * (K x).mass y := by
        unfold l1
        apply Finset.sum_le_sum
        intro y _
        rw [he]
        calc
          _ ≤ ∑ x, |(p.mass x - q.mass x) * (K x).mass y| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := by simp only [abs_mul, abs_of_nonneg ((K _).nonneg _)]
      _ = l1 p q := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, Law.total, mul_one, l1]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem l1_mix_le (w : Law A) (p : A → Law B) (q : Law B) :
    l1 (mix w p) q ≤ ∑ x, w.mass x * l1 (p x) q := by
  have he : ∀ y, (mix w p).mass y - q.mass y =
      ∑ x, w.mass x * ((p x).mass y - q.mass y) := by
    intro y
    simp only [mix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.total, one_mul]
  calc
    l1 (mix w p) q ≤ ∑ y, ∑ x, w.mass x * |(p x).mass y - q.mass y| := by
      unfold l1
      apply Finset.sum_le_sum
      intro y _
      rw [he]
      calc
        _ ≤ ∑ x, |w.mass x * ((p x).mass y - q.mass y)| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp only [abs_mul, abs_of_nonneg (w.nonneg _)]
    _ = ∑ x, w.mass x * l1 (p x) q := by
      rw [Finset.sum_comm]
      simp only [l1, Finset.mul_sum]

/-- Lemma 2.1(c): arbitrary mixtures preserve a uniform squared-L1 bound. -/
theorem l1_sq_mix_le (w : Law A) (p : A → Law B) (q : Law B) (D : ℝ)
    (hD : ∀ x, l1 (p x) q ^ 2 ≤ D) : l1 (mix w p) q ^ 2 ≤ D := by
  have hlin := l1_mix_le w p q
  have hn : 0 ≤ ∑ x, w.mass x * l1 (p x) q :=
    Finset.sum_nonneg fun x _ => mul_nonneg (w.nonneg x) (l1_nonneg _ _)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w.mass x * l1 (p x) q)
    (f := w.mass) (g := fun x => w.mass x * l1 (p x) q ^ 2)
    (fun x _ => w.nonneg x)
    (fun x _ => mul_nonneg (w.nonneg x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  rw [w.total, one_mul] at hc
  have hb : ∑ x, w.mass x * l1 (p x) q ^ 2 ≤ D := by
    calc
      _ ≤ ∑ x, w.mass x * D := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hD x) (w.nonneg x)
      _ = D := by rw [← Finset.sum_mul, w.total, one_mul]
  have hs := (sq_le_sq₀ (l1_nonneg (mix w p) q) hn).mpr hlin
  exact hs.trans (hc.trans hb)

/-- The elementary one-coordinate comparison used in Lemma 2.2. -/
theorem sqrt_difference_sq_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ (p - q) ^ 2 / q := by
  have hp' := Real.sqrt_nonneg p
  have hq' := Real.sqrt_nonneg q
  have hsp := Real.sq_sqrt hp
  have hsq' := Real.sq_sqrt hq.le
  have hfac : (p - q) ^ 2 =
      (Real.sqrt p - Real.sqrt q) ^ 2 * (Real.sqrt p + Real.sqrt q) ^ 2 := by
    have he : p - q = (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) := by
      nlinarith
    rw [he, mul_pow]
  apply (le_div_iff₀ hq).mpr
  rw [hfac]
  have hsum : q ≤ (Real.sqrt p + Real.sqrt q) ^ 2 := by
    nlinarith [mul_nonneg hp' hq']
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

end BurstPipes
