import Multilocus.Finite
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

namespace Multilocus

open scoped Classical

open scoped BigOperators

theorem sample_mass_histogram {A : Type*} [Fintype A] (p : Law A) (n : ℕ)
    (x : Fin n → A) :
    (sampleLaw p n).mass x = ∏ a, p.mass a ^ (Finset.univ.filter (fun i => x i = a)).card := by
  classical
  have h := Finset.prod_fiberwise' (Finset.univ : Finset (Fin n)) x p.mass
  simpa [sampleLaw, productLaw, Finset.prod_const] using h.symm

theorem mass_eq_of_typeCode_eq {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p : ∀ j, Law (A j)) (n : J → ℕ)
    (x y : Data J A n) (h : typeCode n x = typeCode n y) :
    (dataLaw p n).mass x = (dataLaw p n).mass y := by
  classical
  change (∏ j, (sampleLaw (p j) (n j)).mass (x j)) =
    ∏ j, (sampleLaw (p j) (n j)).mass (y j)
  apply Finset.prod_congr rfl
  intro j _
  rw [sample_mass_histogram, sample_mass_histogram]
  apply Finset.prod_congr rfl
  intro a _
  have hc := congrArg (fun c : Code J A n => (c j a).val) h
  change (Finset.univ.filter (fun i => x j i = a)).card =
    (Finset.univ.filter (fun i => y j i = a)).card at hc
  rw [hc]

theorem card_code {J : Type*} [Fintype J] (A : J → Type*)
    [∀ j, Fintype (A j)] (n : J → ℕ) :
    Fintype.card (Code J A n) = typeCount A n := by
  classical
  simp [Code, typeCount, Fintype.card_pi, Fintype.card_fun]

theorem affinity_data {J : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p q : ∀ j, Law (A j)) (n : J → ℕ) :
    affinity (dataLaw p n) (dataLaw q n) = ∏ j, affinity (p j) (q j) ^ n j := by
  unfold dataLaw
  rw [affinity_product]
  apply Finset.prod_congr rfl
  intro j _
  unfold sampleLaw
  rw [affinity_product]
  simp

/-- The exact type-count bound, before using a common separation constant. -/
theorem multilocus_affinity_bound {J Θ : Type*} [Fintype J] {A : J → Type*}
    [∀ j, Fintype (A j)] (p : ∀ j, Law (A j))
    (q : Θ → ∀ j, Law (A j)) (bad : Θ → Prop) (n : J → ℕ)
    (a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (hsep : ∀ θ, bad θ → (∏ j, affinity (p j) (q θ j) ^ n j) ≤ R) :
    eventMass (dataLaw p n) (misleading p q bad n a) ≤ (typeCount A n : ℝ) * R / a := by
  have h := finite_code_bound (dataLaw p n) (fun θ => dataLaw (q θ) n) bad (typeCode n)
    (mass_eq_of_typeCode_eq p n)
    (fun θ => mass_eq_of_typeCode_eq (q θ) n) a R ha.le hR
    (fun θ hθ => by rw [affinity_data]; exact hsep θ hθ)
  rw [card_code] at h
  apply (le_div_iff₀ ha).mpr
  calc
    eventMass (dataLaw p n) (misleading p q bad n a) * a =
        a * eventMass (dataLaw p n) (misleading p q bad n a) := mul_comm _ _
    _ ≤ _ := h

/-- Independent blocks with a common L1-separated observed marginal. -/
theorem multilocus_marginal_bound {J Θ B : Type*} [Fintype J] [Fintype B]
    {A : J → Type*} [∀ j, Fintype (A j)] (p : ∀ j, Law (A j))
    (q : Θ → ∀ j, Law (A j)) (bad : Θ → Prop) (f : ∀ j, A j → B)
    (n : J → ℕ) (a δ : ℝ) (ha : 0 < a) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hgap : ∀ θ, bad θ → ∀ j, δ ≤ l1 (pushLaw (p j) (f j)) (pushLaw (q θ j) (f j))) :
    eventMass (dataLaw p n) (misleading p q bad n a) ≤
      (typeCount A n : ℝ) * (1 - δ ^ 2 / 8) ^ (∑ j, n j) / a := by
  have hr : 0 ≤ 1 - δ ^ 2 / 8 := by nlinarith
  apply multilocus_affinity_bound p q bad n a _ ha (pow_nonneg hr _)
  intro θ hθ
  calc
    (∏ j, affinity (p j) (q θ j) ^ n j) ≤ ∏ j, (1 - δ ^ 2 / 8) ^ n j := by
      apply Finset.prod_le_prod₀
      · intro j _; exact pow_nonneg (affinity_nonneg _ _) _
      · intro j _
        apply pow_le_pow_left₀ (affinity_nonneg _ _)
        apply affinity_of_l1_gap _ _ hδ
        exact (hgap θ hθ j).trans (l1_push_le _ _ _)
    _ = (1 - δ ^ 2 / 8) ^ (∑ j, n j) := by rw [Finset.prod_pow_eq_pow_sum]

theorem typeCount_le_polynomial {J : Type*} [Fintype J] (A : J → Type*)
    [∀ j, Fintype (A j)] (n : J → ℕ) :
    typeCount A n ≤ ((∑ j, n j) + 1) ^ (∑ j, Fintype.card (A j)) := by
  classical
  unfold typeCount
  calc
    (∏ j, (n j + 1) ^ Fintype.card (A j))
      ≤ ∏ j, ((∑ j, n j) + 1) ^ Fintype.card (A j) := by
        apply Finset.prod_le_prod
        intro j _
        apply Nat.pow_le_pow_left
        exact Nat.add_le_add_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) 1
    _ = ((∑ j, n j) + 1) ^ (∑ j, Fintype.card (A j)) := by
        rw [Finset.prod_pow_eq_pow_sum]

theorem polynomial_geometric_limit (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ d * r ^ n) Filter.atTop (nhds 0) := by
  have hbase := tendsto_pow_const_mul_const_pow_of_lt_one d hr hr1
  have hupper : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ d * ((n : ℝ) ^ d * r ^ n))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hbase.const_mul (2 ^ d : ℝ)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => by positivity)) _ hupper
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : ((n : ℝ) + 1) ^ d ≤ (2 * (n : ℝ)) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  calc
    ((n : ℝ) + 1) ^ d * r ^ n ≤ (2 * (n : ℝ)) ^ d * r ^ n :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg hr n)
    _ = (2 : ℝ) ^ d * ((n : ℝ) ^ d * r ^ n) := by rw [mul_pow]; ring

end Multilocus
