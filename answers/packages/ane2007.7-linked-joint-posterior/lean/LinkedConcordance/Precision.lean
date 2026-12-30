module

public import LinkedConcordance.Likelihood
public import LinkedConcordance.ErrorDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {p : Matrix V V ℝ}

lemma limited_sum (d : Duration) (hp : substochastic p) (v : V → ℝ)
    (hv : ∀ i, |v i| ≤ 1) (i : V) (j : ℕ) :
    |d.weight j * (p ^ j).mulVec v i| ≤ d.weight j := by
  rw [abs_mul, abs_of_nonneg ((weight_mass d).1 j)]
  exact mul_le_of_le_one_right ((weight_mass d).1 j)
    (substochastic_vec (substochastic_pow hp j) v hv i)

lemma exact_contraction (d : Duration) (hp : substochastic p) (v : V → ℝ)
    (hv : ∀ i, |v i| ≤ 1) (i : V) : |d.action p v i| ≤ 1 := by
  have hm := (weight_mass d).2
  have h := duration_action d hp v i
  have hl := limited_sum d hp v hv i
  exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (hl j)).1) hm.neg h,
    hasSum_le (fun j => (abs_le.mp (hl j)).2) h hm⟩

lemma cut_bound (d : Duration) (hp : substochastic p) (b : ℕ) (v w : V → ℝ) (δ : ℝ)
    (hv : ∀ i, |v i| ≤ 1) (hw : ∀ i, |v i - w i| ≤ δ) (i : V) :
    |d.action p v i - d.cut p b w i| ≤ d.tail b + δ := by
  refine le_trans (abs_sub_le _ (d.cut p b v i) _) (add_le_add ?_ ?_)
  · have hm := (hasSum_nat_add_iff' (b + 1)).mpr (weight_mass d).2
    have h := (hasSum_nat_add_iff' (b + 1)).mpr (duration_action d hp v i)
    have hl := limited_sum d hp v hv i
    exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (hl _)).1) hm.neg h,
      hasSum_le (fun j => (abs_le.mp (hl _)).2) h hm⟩
  · have hm := (hasSum_nat_add_iff' (b + 1)).mpr (weight_mass d).2
    have hle : ∑ j ∈ Finset.range (b + 1), d.weight j ≤ 1 :=
      sub_nonneg.mp (HasSum.nonneg (fun j => (weight_mass d).1 _) hm)
    unfold Duration.cut
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ j ∈ Finset.range (b + 1), d.weight j * δ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg ((weight_mass d).1 j)]
        have ht := substochastic_vec (substochastic_pow hp j) (v - w) hw i
        rw [Matrix.mulVec_sub, Pi.sub_apply] at ht
        exact mul_le_mul_of_nonneg_left ht ((weight_mass d).1 j)
      _ ≤ δ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left ((abs_nonneg _).trans (hw i)) hle

/-- `prop:truncation` The root error and discarded epoch masses add. -/
theorem score_error (es : List (Epoch V n k)) (a : Mask n k)
    (b : Epoch V n k → ℕ) (v w : V → ℝ) (δ : ℝ)
    (hv : ∀ i, |v i| ≤ 1) (hw : ∀ i, |v i - w i| ≤ δ) (i : V) :
    |(es.foldr (fun e => e.runMask a) v) i - approximant es a b w i| ≤
      (es.map fun e => e.duration.tail (b e)).sum + δ := by
  have hb (ss : List (Epoch V n k)) (u : V) :
      |(ss.foldr (fun e => e.runMask a) v) u| ≤ 1 := by
    induction ss generalizing u with
    | nil => exact hv u
    | cons e ss ih =>
      exact exact_contraction e.duration (e.chain.spectral_sub a)
        (fun t => ss.foldr (fun x => x.runMask a) v (e.relabel t)) (fun _ => ih _) u
  induction es generalizing i with
  | nil => simpa [approximant] using hw i
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, add_assoc, List.foldr_cons, approximant]
    exact cut_bound e.duration (e.chain.spectral_sub a) (b e)
      (fun t => es.foldr (fun x => x.runMask a) v (e.relabel t))
      (fun t => approximant es a b w (e.relabel t)) _ (fun _ => hb es _)
      (fun _ => ih _) i

/-- `prop:truncation` Even-mask root scores lie in the unit ball. -/
theorem root_range [Fintype H] [DecidableEq H] (r : Root V H n k) (a : Mask n k)
    (ha : evenMask a) (h : H) (i : V) : |r.score a h i| ≤ 1 := by
  have he := congrFun (root_transform r h a) i
  rw [ite_eq_left ha] at he
  rw [← he]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ = ∑ y, r.law h (i,y) := Finset.sum_congr rfl fun y _ => by
      rw [abs_mul, signCharacter, mul_one, abs_of_nonneg (root_nonneg _ _ _)]
    _ ≤ ∑ l, ∑ y, r.law l (i,y) := Finset.single_le_sum
      (f := fun l => ∑ y, r.law l (i,y))
      (fun l _ => Finset.sum_nonneg fun y _ => root_nonneg r l (i,y)) (Finset.mem_univ h)
    _ = 1 := root_mass r i

/-- `prop:truncation` Each column retains half its masks for a nonempty sample. -/
theorem mask_count (n k : ℕ) (hn : 0 < n) :
    ∑ a : Mask n k, (if evenMask a then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ n / 2) ^ k := by
  have h : ∑ s : Finset (Samples n), (if s.card % 2 = 0 then (1 : ℝ) else 0) =
      (2 : ℝ) ^ n / 2 := by
    have alt := Finset.sum_pow_mul_eq_add_pow (-1 : ℝ) 1 (Finset.univ (α := Samples n))
    simp [Finset.powerset_univ, Samples, ne_of_gt hn] at alt
    have e (s : Finset (Samples n)) : (if s.card % 2 = 0 then (1 : ℝ) else 0) =
        (1 + (-1) ^ s.card) / 2 := by
      have p := signParity true s.card
      rcases Nat.mod_two_eq_zero_or_one s.card with ho | ho <;>
        norm_num [ho, sign] at p ⊢ <;> norm_num [p]
    simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, alt, add_zero]
    simp [Samples, Fintype.card_finset]
  have g := Fintype.prod_sum (fun (_ : Fin k) (s : Finset (Samples n)) =>
    if s.card % 2 = 0 then (1 : ℝ) else 0)
  simp only [h, Finset.prod_boole, Finset.mem_univ, forall_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at g
  refine Eq.trans ?_ g.symm
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold evenMask
  split
  · rename_i he
    exact ite_eq_left he
  · rename_i he
    exact ite_eq_right he

/-- `prop:truncation` A uniform coefficient error shrinks by a factor of two per column. -/
theorem inversion_error (hn : 0 < n) (f g : Mask n k → H → ℝ) (ε : ℝ)
    (y : Pattern n k) (h : H)
    (hfg : ∀ a, evenMask a → |f a h - g a h| ≤ ε) :
    |inversion f y h - inversion g y h| ≤ ε / 2 ^ k := by
  unfold inversion
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((2 : ℝ) ^ (n * k))⁻¹ *
        ∑ a : Mask n k, (if evenMask a then (1 : ℝ) else 0) * ε := by
      refine mul_le_mul_of_nonneg_left
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
      split
      · rename_i ha
        rw [← mul_sub, abs_mul, signCharacter, one_mul, one_mul]
        exact hfg _ ha
      · simp
    _ = _ := by rw [← Finset.sum_mul, mask_count _ _ hn, div_pow, pow_mul]; field_simp

/-- `prop:truncation` Positive lower evidence gives explicit posterior enclosures. -/
theorem posterior_interval {A : Type*} [Fintype A]
    (low w high : A → ℝ) (h₀ : ∀ i, 0 ≤ low i)
    (hl : ∀ i, low i ≤ w i) (hh : ∀ i, w i ≤ high i)
    (h : 0 < ∑ i, low i) (i : A) :
    low i / (∑ j, high j) ≤ w i / (∑ j, w j) ∧
      w i / (∑ j, w j) ≤ high i / (∑ j, low j) := by
  have l := Finset.sum_le_sum (s := Finset.univ) fun j _ => hl j
  have u := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
  have p := (h₀ i).trans (hl i)
  exact ⟨div_le_div₀ p (hl i) (h.trans_le l) u, div_le_div₀ (p.trans (hh i)) (hh i) h l⟩

end LinkedConcordance
