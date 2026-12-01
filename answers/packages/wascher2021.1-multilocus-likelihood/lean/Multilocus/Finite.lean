import Multilocus.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Multilocus

open scoped Classical

open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

theorem affinity_nonneg (p q : Law A) : 0 ≤ affinity p q :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem affinity_le_one (p q : Law A) : affinity p q ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => Real.sqrt (p.mass a)) (fun a => Real.sqrt (q.mass a))
  simp only [Real.sq_sqrt (p.nonneg _), Real.sq_sqrt (q.nonneg _), p.total, q.total,
    mul_one] at h
  change affinity p q ^ 2 ≤ 1 at h
  nlinarith [affinity_nonneg p q]

theorem l1_nonneg (p q : Law A) : 0 ≤ l1 p q :=
  Finset.sum_nonneg (fun a _ => abs_nonneg _)

theorem l1_le_two (p q : Law A) : l1 p q ≤ 2 := by
  calc
    l1 p q ≤ ∑ a, (p.mass a + q.mass a) := by
      apply Finset.sum_le_sum
      intro a _
      exact (abs_sub_le (p.mass a) 0 (q.mass a)).trans (by simp [abs_of_nonneg (p.nonneg a),
        abs_of_nonneg (q.nonneg a)])
    _ = 2 := by rw [Finset.sum_add_distrib, p.total, q.total]; norm_num

theorem l1_affinity (p q : Law A) : l1 p q ^ 2 ≤ 8 * (1 - affinity p q) := by
  let u := fun a => Real.sqrt (p.mass a)
  let v := fun a => Real.sqrt (q.mass a)
  have hu : ∀ a, (u a) ^ 2 = p.mass a := fun a => Real.sq_sqrt (p.nonneg a)
  have hv : ∀ a, (v a) ^ 2 = q.mass a := fun a => Real.sq_sqrt (q.nonneg a)
  have hdiff : ∀ a, |p.mass a - q.mass a| = |u a - v a| * (u a + v a) := by
    intro a
    have heq : p.mass a - q.mass a = (u a - v a) * (u a + v a) := by
      nlinarith [hu a, hv a]
    rw [heq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsminus : ∑ a, |u a - v a| ^ 2 = 2 - 2 * affinity p q := by
    calc
      (∑ a, |u a - v a| ^ 2) = ∑ a, (p.mass a + q.mass a - 2 * (u a * v a)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [sq_abs]
        nlinarith [hu a, hv a]
      _ = (∑ a, p.mass a) + (∑ a, q.mass a) - 2 * ∑ a, u a * v a := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 - 2 * affinity p q := by rw [p.total,q.total]; norm_num [affinity,u,v]
  have hsplus : ∑ a, (u a + v a) ^ 2 = 2 + 2 * affinity p q := by
    calc
      (∑ a, (u a + v a) ^ 2) = ∑ a, (p.mass a + q.mass a + 2 * (u a * v a)) := by
        apply Finset.sum_congr rfl
        intro a _
        nlinarith [hu a, hv a]
      _ = (∑ a, p.mass a) + (∑ a, q.mass a) + 2 * ∑ a, u a * v a := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 + 2 * affinity p q := by rw [p.total,q.total]; norm_num [affinity,u,v]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => |u a - v a|) (fun a => u a + v a)
  rw [hsminus, hsplus] at hcs
  have hl : l1 p q = ∑ a, |u a - v a| * (u a + v a) := by
    unfold l1
    exact Finset.sum_congr rfl (fun a _ => hdiff a)
  rw [← hl] at hcs
  nlinarith [sq_nonneg (1 - affinity p q)]

theorem affinity_of_l1_gap (p q : Law A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : δ ≤ l1 p q) : affinity p q ≤ 1 - δ ^ 2 / 8 := by
  have hs := l1_affinity p q
  have hsq : δ ^ 2 ≤ l1 p q ^ 2 := pow_le_pow_left₀ hδ hgap 2
  linarith

theorem l1_push_le (p q : Law A) (f : A → B) : l1 (pushLaw p f) (pushLaw q f) ≤ l1 p q := by
  classical
  calc
    l1 (pushLaw p f) (pushLaw q f)
      = ∑ b, |∑ a ∈ Finset.univ.filter (fun a => f a = b), (p.mass a - q.mass a)| := by
          simp only [l1, pushLaw, Finset.sum_sub_distrib]
    _ ≤ ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), |p.mass a - q.mass a| := by
          exact Finset.sum_le_sum (fun b _ => Finset.abs_sum_le_sum_abs _ _)
    _ = l1 p q := by
          exact Finset.sum_fiberwise Finset.univ f (fun a => |p.mass a - q.mass a|)

theorem sqrt_prod {I : Type*} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        Real.sqrt_mul (hf i (Finset.mem_insert_self _ _))]
      rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem affinity_product {I : Type*} [Fintype I] [DecidableEq I] {D : I → Type*}
    [∀ i, Fintype (D i)] (p q : ∀ i, Law (D i)) :
    affinity (productLaw p) (productLaw q) = ∏ i, affinity (p i) (q i) := by
  classical
  unfold affinity
  change (∑ x : (∀ i, D i), Real.sqrt (∏ i, (p i).mass (x i)) *
    Real.sqrt (∏ i, (q i).mass (x i))) = _
  simp_rw [sqrt_prod _ _ (fun i _ => (p i).nonneg _),
    sqrt_prod _ _ (fun i _ => (q i).nonneg _), ← Finset.prod_mul_distrib]
  have h := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (D i)))
    (fun i a => Real.sqrt ((p i).mass a) * Real.sqrt ((q i).mass a))
  simpa only [Fintype.piFinset_univ] using h.symm

theorem ratio_point {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (h : a ^ 2 * u ≤ v) : a * u ≤ Real.sqrt u * Real.sqrt v := by
  have hs : (a * Real.sqrt u) ^ 2 ≤ (Real.sqrt v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    exact h
  have hroot := (sq_le_sq₀ (mul_nonneg ha (Real.sqrt_nonneg u))
    (Real.sqrt_nonneg v)).mp hs
  have hm := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg u)
  calc
    a * u = Real.sqrt u * (a * Real.sqrt u) := by
      nlinarith [Real.sq_sqrt hu]
    _ ≤ Real.sqrt u * Real.sqrt v := hm

/-- A likelihood class may be infinite. Only its finite empirical-type code is counted. -/
theorem finite_code_bound {X C Θ : Type*} [Fintype X] [Fintype C]
    (p : Law X) (q : Θ → Law X) (bad : Θ → Prop) (code : X → C)
    (hp : ∀ x y, code x = code y → p.mass x = p.mass y)
    (hq : ∀ θ x y, code x = code y → (q θ).mass x = (q θ).mass y)
    (a R : ℝ) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hsep : ∀ θ, bad θ → affinity p (q θ) ≤ R) :
    a * eventMass p (fun x => ∃ θ, bad θ ∧ a ^ 2 * p.mass x ≤ (q θ).mass x)
      ≤ Fintype.card C * R := by
  classical
  let E := fun x => ∃ θ, bad θ ∧ a ^ 2 * p.mass x ≤ (q θ).mass x
  have fiber : ∀ c : C,
      a * (∑ x ∈ Finset.univ.filter (fun x => code x = c), if E x then p.mass x else 0) ≤ R := by
    intro c
    by_cases hc : ∃ θ, bad θ ∧ ∃ y, code y = c ∧ a ^ 2 * p.mass y ≤ (q θ).mass y
    · obtain ⟨θ, hθ, y, hy, hratio⟩ := hc
      calc
        a * (∑ x ∈ Finset.univ.filter (fun x => code x = c), if E x then p.mass x else 0)
          = ∑ x ∈ Finset.univ.filter (fun x => code x = c),
              a * (if E x then p.mass x else 0) := Finset.mul_sum ..
        _ ≤ ∑ x ∈ Finset.univ.filter (fun x => code x = c),
              Real.sqrt (p.mass x) * Real.sqrt ((q θ).mass x) := by
            apply Finset.sum_le_sum
            intro x hx
            have hxy : code x = code y := (Finset.mem_filter.mp hx).2.trans hy.symm
            have hr : a ^ 2 * p.mass x ≤ (q θ).mass x := by
              rw [hp x y hxy, hq θ x y hxy]
              exact hratio
            split_ifs
            · exact ratio_point (p.nonneg x) ((q θ).nonneg x) ha hr
            · simpa using mul_nonneg (Real.sqrt_nonneg (p.mass x)) (Real.sqrt_nonneg ((q θ).mass x))
        _ ≤ affinity p (q θ) := by
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ ≤ R := hsep θ hθ
    · have hzero : ∀ x ∈ Finset.univ.filter (fun x => code x = c), ¬ E x := by
        intro x hx ⟨θ,hθ,hr⟩
        exact hc ⟨θ,hθ,x,(Finset.mem_filter.mp hx).2,hr⟩
      have hs : (∑ x ∈ Finset.univ.filter (fun x => code x = c), if E x then p.mass x else 0) = 0 :=
        Finset.sum_eq_zero (fun x hx => if_neg (hzero x hx))
      simpa [hs] using hR
  calc
    a * eventMass p E = ∑ c : C, a * (∑ x ∈ Finset.univ.filter (fun x => code x = c),
        if E x then p.mass x else 0) := by
      rw [← Finset.mul_sum]
      exact congrArg (a * ·)
        (Finset.sum_fiberwise (Finset.univ : Finset X) code (fun x => if E x then p.mass x else 0)).symm
    _ ≤ ∑ _c : C, R := Finset.sum_le_sum (fun c _ => fiber c)
    _ = Fintype.card C * R := by simp

end Multilocus
