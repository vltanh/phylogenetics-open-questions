module

public import Mathlib


@[expose] public section

/-!
# Finite seed laws for ensemble coverage

All probabilities below are literal uniform probabilities on finite seed spaces.
A seed can produce several guide-stratum outputs; these outputs need not be
independent.  Independence is used only between freshly drawn seeds.

-/

namespace EnsembleCoverage

open scoped BigOperators Classical

noncomputable section

def uniformAverage {Ω : Type*} [Fintype Ω] (f : Ω → ℚ) : ℚ :=
  (∑ x, f x) / (Fintype.card Ω : ℚ)

def probability {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℚ :=
  uniformAverage (fun x => if P x then 1 else 0)

theorem uniformAverage_const {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (c : ℚ) : uniformAverage (fun _ : Ω => c) = c := by
  classical
  have hc : (Fintype.card Ω : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Ω))
  simp only [uniformAverage, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hc]

theorem uniformAverage_nonneg {Ω : Type*} [Fintype Ω]
    (f : Ω → ℚ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ uniformAverage f := by
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)

theorem uniformAverage_mono {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℚ) (h : ∀ x, f x ≤ g x) :
    uniformAverage f ≤ uniformAverage g := by
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem uniformAverage_add {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℚ) :
    uniformAverage (fun x => f x + g x) =
      uniformAverage f + uniformAverage g := by
  simp only [uniformAverage, Finset.sum_add_distrib, add_div]

theorem uniformAverage_sub {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℚ) :
    uniformAverage (fun x => f x - g x) =
      uniformAverage f - uniformAverage g := by
  simp only [uniformAverage, Finset.sum_sub_distrib, sub_div]

theorem probability_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ probability P := by
  apply uniformAverage_nonneg
  intro x
  split_ifs <;> norm_num

theorem probability_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) : probability P ≤ 1 := by
  calc
    probability P ≤ uniformAverage (fun _ : Ω => (1 : ℚ)) := by
      apply uniformAverage_mono
      intro x
      split_ifs <;> norm_num
    _ = 1 := uniformAverage_const 1

theorem probability_mono {Ω : Type*} [Fintype Ω]
    (P Q : Ω → Prop) (h : ∀ x, P x → Q x) :
    probability P ≤ probability Q := by
  apply uniformAverage_mono
  intro x
  by_cases hp : P x
  · simp [hp, h x hp]
  · by_cases hq : Q x <;> simp [hp, hq]

theorem probability_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) : probability (fun x => ¬ P x) = 1 - probability P := by
  unfold probability
  calc
    _ = uniformAverage (fun x : Ω => 1 - (if P x then 1 else 0 : ℚ)) := by
      apply congrArg uniformAverage
      funext x
      by_cases h : P x <;> simp [h]
    _ = _ := by rw [uniformAverage_sub, uniformAverage_const]

theorem probability_eq_card {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    probability P = ((Finset.univ.filter P).card : ℚ) /
      (Fintype.card Ω : ℚ) := by
  classical
  simp [probability, uniformAverage]

/-- A uniform function `Fin m → Seed` is exactly an iid, with-replacement seed
batch.  This identity derives its product law by a finite sum of products. -/
theorem iid_average_product {Seed : Type*} [Fintype Seed]
    (m : ℕ) (f : Seed → ℚ) :
    uniformAverage (fun x : Fin m → Seed => ∏ i, f (x i)) =
      (uniformAverage f) ^ m := by
  classical
  simp only [uniformAverage, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [← Fintype.sum_pow, div_pow]

theorem iid_probability_all {Seed : Type*} [Fintype Seed]
    (m : ℕ) (P : Seed → Prop) :
    probability (fun x : Fin m → Seed => ∀ i, P (x i)) =
      (probability P) ^ m := by
  classical
  calc
    _ = uniformAverage (fun x : Fin m → Seed => ∏ i, (if P (x i) then 1 else 0 : ℚ)) := by
      unfold probability
      apply congrArg uniformAverage
      funext x
      by_cases hx : ∀ i, P (x i)
      · simp [hx]
      · obtain ⟨i, hi⟩ := not_forall.mp hx
        rw [if_neg hx]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    _ = _ := iid_average_product m (fun s => if P s then 1 else 0)

/-- Uniform averaging over a finite product is iterated uniform averaging.
This is the independence bridge used for the complete adaptive sampling tape. -/
theorem uniformAverage_prod {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℚ) :
    uniformAverage (fun x : A × B => f x.1 x.2) =
      uniformAverage (fun a => uniformAverage (fun b => f a b)) := by
  classical
  simp only [uniformAverage, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul]
  rw [← Finset.sum_div]
  rw [div_div]
  congr 1
  ring

/-- The uniform law on a tuple of finite seeds is the product of the coordinate
laws.  This is the runtime bridge when each guide stratum receives its own
independently drawn positive integer seed. -/
theorem uniformAverage_tensor {I Seed : Type*} [Fintype I] [Fintype Seed]
    (f : I → Seed → ℚ) :
    uniformAverage (fun x : I → Seed => ∏ i, f i (x i)) =
      ∏ i, uniformAverage (f i) := by
  classical
  simp only [uniformAverage, Fintype.card_fun, Nat.cast_pow]
  rw [← Fintype.prod_sum, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ]

theorem uniformAverage_coordinate {I Seed : Type*}
    [Fintype I] [Fintype Seed] [Nonempty Seed] (i : I) (f : Seed → ℚ) :
    uniformAverage (fun x : I → Seed => f (x i)) = uniformAverage f := by
  classical
  calc
    _ = uniformAverage (fun x : I → Seed =>
        ∏ j, if j = i then f (x j) else 1) := by
      congr 1
      funext x
      exact (Fintype.prod_ite_eq' i (fun j => f (x j))).symm
    _ = ∏ j, uniformAverage (fun s : Seed => if j = i then f s else 1) :=
      uniformAverage_tensor (fun j s => if j = i then f s else 1)
    _ = ∏ j : I, if j = i then uniformAverage f else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · simp only [hj, if_true]
      · simp only [hj, if_false, uniformAverage_const]
    _ = uniformAverage f :=
      Fintype.prod_ite_eq' i (fun _ => uniformAverage f)

theorem coordinate_probability {I Seed : Type*}
    [Fintype I] [Fintype Seed] [Nonempty Seed] (i : I) (P : Seed → Prop) :
    probability (fun x : I → Seed => P (x i)) = probability P :=
  uniformAverage_coordinate i (fun s => if P s then 1 else 0)

abbrev Batch (Seed : Type*) (m : ℕ) := Fin m → Seed

variable {Column Seed Stratum : Type*}
  [DecidableEq Column] [Fintype Seed]

def risk (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) (h : Stratum) : ℚ :=
  probability (fun seed => ¬ output h seed ⊆ seen)

def Passes (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) {m : ℕ} (batch : Batch Seed m) : Prop :=
  ∀ i h, output h (batch i) ⊆ seen

def Unsafe (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) (ε : ℚ) : Prop :=
  ∃ h, ε < risk output seen h

theorem risk_nonneg (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) (h : Stratum) : 0 ≤ risk output seen h :=
  probability_nonneg _

theorem risk_le_one [Nonempty Seed]
    (output : Stratum → Seed → Finset Column)
    (seen : Finset Column) (h : Stratum) : risk output seen h ≤ 1 :=
  probability_le_one _

/-- Adding observed columns cannot increase any stratum's missing-column risk. -/
theorem risk_antitone (output : Stratum → Seed → Finset Column)
    (seen more : Finset Column) (hsub : seen ⊆ more) (h : Stratum) :
    risk output more h ≤ risk output seen h := by
  apply probability_mono
  intro seed hn hs
  exact hn (Finset.Subset.trans hs hsub)

/-- Independent per-stratum scalar seed draws, as used by the executable,
instantiate the model by a tuple seed without changing any stratum's risk. -/
theorem tuple_seed_risk [Fintype Stratum] [Nonempty Seed]
    (output : Stratum → Seed → Finset Column) (seen : Finset Column)
    (h : Stratum) :
    risk (fun h (seeds : Stratum → Seed) => output h (seeds h)) seen h =
      risk output seen h :=
  coordinate_probability h (fun seed => ¬ output h seed ⊆ seen)

end

end EnsembleCoverage
