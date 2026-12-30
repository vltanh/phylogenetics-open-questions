module

public import InheritanceMoments.PopulationDefs
public import InheritanceMoments.Profiles

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem folded_label (l : List DNA) (x : DNA) :
    character (l.foldr combine neutral) x = (l.map fun k => character k x).prod := by
  induction l with
  | nil => exact character_identity x
  | cons k l ih => simp [← character_product, ih]

theorem grouped_label {J B : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (k : J → DNA) (z : B → DNA) :
    pattern k (z ∘ ρ) = pattern (groupLabel ρ k) z := by
  classical
  unfold pattern
  rw [← Finset.prod_fiberwise _ ρ (fun i => character (k i) ((z ∘ ρ) i))]
  apply Finset.prod_congr rfl
  intro b _
  rw [groupLabel,folded_label,List.map_map, ← List.prod_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_filter.mp hi).2]

theorem character_shift (x z k : DNA) :
    character k (combine x z) = character k x * character k z := by
  have he (i j : DNA) : character i j = character j i := by
    unfold character signBit
    simp [Bool.and_comm]
  rw [he, ← character_product, he x, he z]

theorem translate_character {J B : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (k x : J → DNA) (z : B → DNA) :
    pattern k (shift ρ z x) = pattern k x * pattern (groupLabel ρ k) z := by
  rw [← grouped_label]
  simp [pattern, shift, character_shift, Finset.prod_mul_distrib]

theorem shift_involution {J B : Type*} (ρ : J → B) (z : B → DNA) :
    Function.Involutive (shift ρ z) := by
  intro x
  funext j
  simp [shift,combine]

theorem substitution_increment (x y : DNA) (t : ℝ) :
    substitution t x y = substitution t neutral (combine x y) := by
  rw [substitution_split,substitution_split]
  simp only [eq_comm (a := neutral), forced_mode]
  simp only [eq_comm (a := y)]

theorem transform_shift {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (k : J → DNA) (z : B → DNA) (v : ArrayDNA J) :
    transform (v ∘ shift ρ z) k = transform v k * pattern (groupLabel ρ k) z := by
  unfold transform
  rw [Finset.sum_mul]
  apply Fintype.sum_equiv (shift_involution ρ z).toPerm
  intro x
  change v (shift ρ z x) * _ = v (shift ρ z x) * pattern k (shift ρ z x) * _
  rw [translate_character]
  have hs : pattern (groupLabel ρ k) z * pattern (groupLabel ρ k) z = 1 := by
    rw [block_product]
    simp [pattern,combine,character,signBit]
  rw [mul_assoc, mul_assoc, hs, mul_one]

theorem branch_transform {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (r d t : ℝ) (v : ArrayDNA J) (k : J → DNA) :
    transform (branch ρ r d t v) k =
      Real.exp (-(r + d * activeSites (groupLabel ρ k))*t) * transform v k := by
  unfold transform branch
  simp_rw [mul_assoc,Finset.sum_mul,mul_assoc,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have ht (z : B → DNA) : (∑ y, v (shift ρ z y) * pattern k y) =
      transform v k * pattern (groupLabel ρ k) z := transform_shift ρ k z v
  simp_rw [ht, mul_left_comm _ (transform v k), ← Finset.mul_sum]
  rw [block_eigen _ (fun _ => neutral)]
  have h1 : pattern (groupLabel ρ k) (fun _ => neutral) = 1 := by
    simp [pattern,neutral,character,signBit]
  rw [h1, mul_one, mul_comm (transform v k), ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem ancestral_transform {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (ρ : J → B) (k : J → DNA) :
    transform (ancestral ρ) k = if ∀ b, groupLabel ρ k b = neutral then 1 else 0 := by
  unfold transform ancestral
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [grouped_label, root_character]

theorem transform_add {J : Type*} [Fintype J] [DecidableEq J] (k : J → DNA)
    (f g : ArrayDNA J) :
    transform (fun y => f y + g y) k = transform f k + transform g k := by
  simp [transform,add_mul,Finset.sum_add_distrib]

theorem transform_list {A J : Type*} [Fintype J] [DecidableEq J] (k : J → DNA)
    (l : List A) (w : A → ℝ) (v : A → ArrayDNA J) :
    transform (fun y => (l.map fun e => w e * v e y).sum) k =
      (l.map fun e => w e * transform (v e) k).sum := by
  induction l with
  | nil => simp [transform]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [transform_add k (fun y => w a * v a y), ih]
    simp [transform,mul_assoc,Finset.mul_sum]

theorem transform_continuous_iff {J : Type*} [Fintype J] [DecidableEq J]
    (F : ℝ → ArrayDNA J) :
    (∀ k, Continuous (fun x => transform (F x) k)) ↔ ∀ y, Continuous (fun x => F x y) := by
  constructor
  · intro h y
    have he : (fun x => F x y) = fun x =>
        (∑ k, transform (F x) k * pattern k y) / 4^Fintype.card J :=
      funext fun x => (inversion (F x) y).symm
    rw [he]
    fun_prop
  · intro h k
    unfold transform
    fun_prop

theorem transform_interval {J : Type*} [Fintype J] [DecidableEq J]
    (F : ℝ → ArrayDNA J) (h : ∀ k, Continuous (fun x => transform (F x) k))
    (k : J → DNA) (t : ℝ) :
    transform (fun y => ∫ x in (0:ℝ)..t, F x y) k =
      ∫ x in (0:ℝ)..t, transform (F x) k := by
  have hc := (transform_continuous_iff F).mp h
  unfold transform
  rw [intervalIntegral.integral_finsetSum _]
  · simp_rw [intervalIntegral.integral_mul_const]
  · exact fun y _ => ((hc y).mul continuous_const).intervalIntegrable _ _

theorem transform_integral {J : Type*} [Fintype J] [DecidableEq J]
    (F : ℝ → ArrayDNA J) (μ : Measure ℝ) (h : ∀ k, Integrable (fun x => transform (F x) k) μ)
    (k : J → DNA) :
    transform (fun y => ∫ x, F x y ∂μ) k =
      ∫ x, transform (F x) k ∂μ := by
  have hi (y : J → DNA) : Integrable (fun x => F x y) μ := by
    have he : (fun x => F x y) = fun x =>
        (∑ k, transform (F x) k * pattern k y) / 4^Fintype.card J :=
      funext fun x => (inversion (F x) y).symm
    rw [he]
    exact (integrable_finsetSum _ fun k _ => (h k).mul_const _).div_const _
  unfold transform
  rw [integral_finsetSum _ (fun y _ => (hi y).mul_const _)]
  simp_rw [integral_mul_const]

end

end InheritanceMoments
