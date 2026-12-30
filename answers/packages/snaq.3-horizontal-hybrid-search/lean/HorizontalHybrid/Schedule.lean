module

public import HorizontalHybrid.Mix

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {K m r M : ℕ} {a L b w v u s t : ℝ} {x y : Parameters m r} {i : Fin 3}
  {p p' q q' : QRow}

lemma floor_pos (n : ℕ) (L : ℝ) : 0 < floorCF n L := by
  unfold floorCF
  positivity

lemma run_mass (z : Fin m → Exposure) (t : Fin m → ℝ)
    (h : ∀ i, 0 ≤ t i) (es : List (Fin m)) : mass (backward z t es) := by
  induction es with
  | nil => exact uniform_mass
  | cons e _ ih => exact (z e).step_mass (h e) ih

lemma run_lower (z : Fin m → Exposure) (t : Fin m → ℝ)
    (h : ∀ i, 0 ≤ t i) (j : ∀ i, t i ≤ L) (es : List (Fin m)) (i : Fin 3) :
    floorCF es.length L ≤ backward z t es i := by
  induction es with
  | nil => simp [backward,uniform,floorCF]
  | cons e es ih =>
    have g := (z e).lower (h e) (run_mass z t h es) ih
    refine le_trans ?_ g
    have w : Real.exp (-6 * L) ≤ Real.exp (-6 * t e) := Real.exp_le_exp.mpr (by linarith [j e])
    apply le_trans _ (mul_le_mul_of_nonneg_right w (floor_pos es.length L).le)
    unfold floorCF
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,mul_div_assoc',← Real.exp_add]
    exact le_of_eq (by ring_nf)

lemma run_change (z : Fin m → Exposure) (t s : Fin m → ℝ)
    (h : ∀ i, 0 ≤ t i) (j : ∀ i, 0 ≤ s i) (es : List (Fin m)) (i : Fin 3) :
    |backward z t es i - backward z s es i| ≤
      6 * (es.map (fun e => |t e - s e|)).sum := by
  induction es with
  | nil => simp [backward]
  | cons e es ih =>
    exact ((z e).change (h e) (j e) (run_mass z t h es) ih).trans_eq
      (by simp [mul_add])

lemma toss_mass (g : Fin r → ℝ) (f : Route r → QRow)
    (h : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (u : ∀ w, mass (f w))
    (es : List (Coin r)) (w : Route r) : mass (toss g f es w) := by
  induction es generalizing w with
  | nil => exact u w
  | cons e _ ih =>
    rw [toss]
    exact (ih _).mix (ih _) (h _)

lemma toss_lower (g : Fin r → ℝ) (f : Route r → QRow)
    (h : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (u : ∀ w, b ≤ f w i)
    (es : List (Coin r)) (w : Route r) : b ≤ toss g f es w i := by
  induction es generalizing w with
  | nil => exact u w
  | cons e _ ih =>
    rw [toss]
    exact mix_lower (h _) (ih _) (ih _)

lemma toss_change (g g' : Fin r → ℝ) (f f' : Route r → QRow)
    (h : ∀ j, g j ∈ Set.Icc (0 : ℝ) 1) (j : ∀ k, g' k ∈ Set.Icc (0 : ℝ) 1)
    (u : ∀ w, mass (f w)) (d : ∀ w, |f w i - f' w i| ≤ b)
    (es : List (Coin r)) (w : Route r) :
    |toss g f es w i - toss g' f' es w i| ≤ b +
      (es.map (fun e => |g e.1 - g' e.1|)).sum := by
  induction es generalizing w with
  | nil => simpa [toss] using d w
  | cons e es ih =>
    rw [toss,toss]
    exact (vary_mix (toss_mass g f h u _ _) (toss_mass g f h u _ _) (j _)
      (ih _) (ih _) (g e.1)).trans_eq (by simp;ring)

lemma InBox.nonneg (h : InBox a L x) (ha : 0 ≤ a) (e : Fin m) : 0 ≤ x.length e :=
  ha.trans (h.1 e).1

lemma coin_sum (g g' : Fin r → ℝ) :
    (((univ : Finset (Coin r)).toList).map (fun e => |g e.1 - g' e.1|)).sum =
       4 * ∑ h, |g h - g' h| := by
  rw [← List.sum_toFinset _ (nodup_toList _),toList_toFinset,Fintype.sum_prod_type]
  simp [mul_sum]

/-- `thm:law` First coalescence and independent routing imply the CF bounds. -/
theorem Proof.scheduled_law {K m r : ℕ} {a L : ℝ}
    (z : Schedule K m r) (ha : 0 ≤ a)
    (x y : Parameters m r) (hx : InBox a L x) (hy : InBox a L y) :
    IsCF K (scheduledCF z x) ∧
    (∀ q i, floorCF m L ≤ scheduledCF z x q i) ∧
    ∀ q i, |scheduledCF z x q i - scheduledCF z y q i| ≤ gap x y := by
  have law (q) : mass (scheduledCF z x q) :=
    toss_mass _ _ hx.2 (fun _ => run_mass _ x.length (hx.nonneg ha) _) _ _
  refine ⟨⟨fun q => (law q).1,fun q => (law q).2⟩,?_,?_⟩
  · intro q i
    apply toss_lower _ _ hx.2
    intro b
    simpa using run_lower (z q b) x.length (hx.nonneg ha)
      (fun j => (hx.1 j).2) (List.finRange m) i
  intro q i
  unfold scheduledCF gap
  rw [← coin_sum]
  apply toss_change _ _ _ _ hx.2 hy.2
  · exact fun _ => run_mass _ x.length (hx.nonneg ha) _
  intro b
  simpa only [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] using
    run_change (z q b) x.length y.length (hx.nonneg ha) (hy.nonneg ha) (List.finRange m) i

end
end HorizontalHybrid
