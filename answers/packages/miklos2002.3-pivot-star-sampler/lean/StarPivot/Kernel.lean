module
public import StarPivot.Algebra

public section

namespace StarPivot

private theorem mass_le_one {X : Type} {q : X → ℝ} (hq : law q) (x : X) : q x ≤ 1 := by
  have le := hq.2.1.sum_le_tsum {x} (fun y _ => hq.1 y)
  simpa [hq.2.2] using le

private theorem weighted_summable {X : Type} (q w : X → ℝ)
    (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) :
    Summable fun x => q x * w x :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (hq.1 x) (hw x).1.le)
    (fun x => mul_le_of_le_one_right (hq.1 x) (hw x).2) hq.2.1

private theorem evidence_bounds {X : Type} (q w : X → ℝ)
    (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) :
    0 < evidence q w ∧ evidence q w ≤ 1 := by
  have hsum := weighted_summable q w hq hw
  refine ⟨?_, ?_⟩
  · have hex : ∃ x, 0 < q x := by
      by_contra! h
      have eq : q = 0 := funext fun x => le_antisymm (h x) (hq.1 x)
      have := hq.2.2
      simp [eq] at this
    obtain ⟨x, hx⟩ := hex
    exact hsum.tsum_pos (fun x => mul_nonneg (hq.1 x) (hw x).1.le) x (mul_pos hx (hw x).1)
  · rw [← hq.2.2]
    exact hsum.tsum_le_tsum (fun x => mul_le_of_le_one_right (hq.1 x) (hw x).2) hq.2.1

private theorem posterior_law {X : Type} (q w : X → ℝ)
    (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) : law (posterior q w) := by
  have h := evidence_bounds q w hq hw
  refine ⟨fun x => div_nonneg (mul_nonneg (hq.1 x) (hw x).1.le) h.1.le,
    (weighted_summable q w hq hw).div_const _, ?_⟩
  simp only [posterior, tsum_div_const]
  exact div_self h.1.ne'

private theorem accepted_bounds {X : Type} (q w : X → ℝ)
    (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x z : X) :
    0 ≤ accepted q w x z ∧ accepted q w x z ≤ q z := by
  refine ⟨mul_nonneg (hq.1 z) ?_, mul_le_of_le_one_right (hq.1 z) (min_le_left ..)⟩
  exact le_min zero_le_one (div_nonneg (hw z).1.le (hw x).1.le)

private theorem accepted_sum {X : Type} (q w : X → ℝ) (hq : law q)
    (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x : X) :
    Summable (accepted q w x) ∧ (∑' z, accepted q w x z) ≤ 1 := by
  have hs := Summable.of_nonneg_of_le (fun z => (accepted_bounds q w hq hw x z).1)
    (fun z => (accepted_bounds q w hq hw x z).2) hq.2.1
  refine ⟨hs, ?_⟩
  rw [← hq.2.2]
  exact hs.tsum_le_tsum (fun z => (accepted_bounds q w hq hw x z).2) hq.2.1

theorem kernel_law {X : Type} [Countable X] [DecidableEq X]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x : X) :
    law (kernel q w x) := by
  obtain ⟨hs, hle⟩ := accepted_sum q w hq hw x
  let c := 1 - ∑' z, accepted q w x z
  let d (z : X) := if x = z then c else 0
  have hd : HasSum d c := hasSum_ite_eq' x c
  refine ⟨fun z => add_nonneg (accepted_bounds q w hq hw x z).1 ?_,
    hs.add hd.summable, ?_⟩
  · exact ite_nonneg (sub_nonneg.mpr hle) le_rfl
  · change ∑' z, (accepted q w x z + d z) = 1
    rw [hs.tsum_add hd.summable, hd.tsum_eq]
    dsimp [c]
    ring

private theorem accepted_flow {X : Type} (q w : X → ℝ)
    (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x z : X) :
    posterior q w x * accepted q w x z =
      q x * q z * min (w x) (w z) / evidence q w := by
  have h : w x * min 1 (w z / w x) = min (w x) (w z) := by
    rw [mul_min_of_nonneg _ _ (hw x).1.le, mul_one, mul_div_cancel₀ _ (hw x).1.ne']
  rw [← h]
  unfold posterior accepted
  ring

theorem detailed_balance {X : Type} [Countable X] [DecidableEq X]
    (q w : X → ℝ) (_hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x z : X) :
    posterior q w x * kernel q w x z = posterior q w z * kernel q w z x := by
  by_cases h : x = z
  · subst z
    rfl
  · simp only [kernel, h, Ne.symm h, ite_false, add_zero]
    rw [accepted_flow q w hw x z, accepted_flow q w hw z x, mul_comm (q x) (q z), min_comm]

theorem kernel_minorization {X : Type} [Countable X] [DecidableEq X]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x z : X) :
    evidence q w * posterior q w z ≤ kernel q w x z := by
  have ez : evidence q w * posterior q w z = q z * w z := by
    unfold posterior
    rw [mul_div_cancel₀ _ (evidence_bounds q w hq hw).1.ne']
  rw [ez]
  have hratio : w z ≤ w z / w x := by
    rw [le_div_iff₀ (hw x).1]
    exact mul_le_of_le_one_right (hw z).1.le (hw x).2
  have ha : q z * w z ≤ accepted q w x z :=
    mul_le_mul_of_nonneg_left (le_min (hw z).2 hratio) (hq.1 z)
  exact ha.trans (le_add_of_nonneg_right
    (ite_nonneg (sub_nonneg.mpr (accepted_sum q w hq hw x).2) le_rfl))

theorem augmented_balance {X H : Type} [Countable X] [DecidableEq X] [Countable H]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1)
    (refresh : X → H → ℝ) (_hr : ∀ x, law (refresh x)) (u v : X × H) :
    (posterior q w u.1 * refresh u.1 u.2) * (kernel q w u.1 v.1 * refresh v.1 v.2) =
    (posterior q w v.1 * refresh v.1 v.2) * (kernel q w v.1 u.1 * refresh u.1 u.2) := by
  calc
    _ = (posterior q w u.1 * kernel q w u.1 v.1) *
        (refresh u.1 u.2 * refresh v.1 v.2) := by ring
    _ = (posterior q w v.1 * kernel q w v.1 u.1) *
        (refresh u.1 u.2 * refresh v.1 v.2) := by rw [detailed_balance q w hq hw]
    _ = _ := by ring

theorem tv_trace_refresh {X H : Type} [Countable X] [Countable H] (a b : X → ℝ)
    (ha : law a) (hb : law b) (refresh : X → H → ℝ) (hr : ∀ x, law (refresh x)) :
    tv (fun u : X × H => a u.1 * refresh u.1 u.2)
       (fun u : X × H => b u.1 * refresh u.1 u.2) = tv a b := by
  let weight (u : X × H) := |a u.1 - b u.1| * refresh u.1 u.2
  have hrow (x : X) : ∑' h, weight (x,h) = |a x - b x| := by
    simp [weight, tsum_mul_left, (hr x).2.2]
  have hnonneg : 0 ≤ weight := fun u => mul_nonneg (abs_nonneg _) ((hr u.1).1 u.2)
  have hs : Summable weight := by
    refine (summable_prod_of_nonneg hnonneg).mpr ⟨fun x => (hr x).2.1.mul_left |a x - b x|, ?_⟩
    rw [show (fun x => ∑' h, weight (x,h)) = _ from funext hrow]
    exact (ha.2.1.sub hb.2.1).abs
  have he (u : X × H) : |a u.1 * refresh u.1 u.2 - b u.1 * refresh u.1 u.2| = weight u := by
    rw [← sub_mul, abs_mul, abs_of_nonneg ((hr u.1).1 u.2)]
  simp only [tv, he, hs.tsum_prod, hrow]

private theorem step_law {X : Type} (K : X → X → ℝ) (hK : ∀ x, law (K x))
    (a : X → ℝ) (ha : law a) :
    law (fun z => ∑' x, a x * K x z) := by
  let weight (p : X × X) := a p.1 * K p.1 p.2
  have hrow (x : X) : ∑' z, weight (x,z) = a x := by
    simp [weight, tsum_mul_left, (hK x).2.2]
  have hnonneg : 0 ≤ weight := fun p => mul_nonneg (ha.1 p.1) ((hK p.1).1 p.2)
  have hs : Summable weight := by
    refine (summable_prod_of_nonneg hnonneg).mpr ⟨fun x => (hK x).2.1.mul_left (a x), ?_⟩
    rw [show (fun x => ∑' z, weight (x,z)) = a from funext hrow]
    exact ha.2.1
  refine ⟨fun z => tsum_nonneg (fun x => mul_nonneg (ha.1 x) ((hK x).1 z)), hs.prod_symm.prod, ?_⟩
  change (∑' z, ∑' x, weight (x,z)) = 1
  calc
    _ = ∑' p : X × X, weight p.swap := hs.prod_symm.tsum_prod.symm
    _ = ∑' p : X × X, weight p := (Equiv.prodComm X X).tsum_eq weight
    _ = ∑' x, a x := by rw [hs.tsum_prod]; simp only [hrow]
    _ = 1 := ha.2.2

private theorem evolve_law {X : Type} (K : X → X → ℝ) (hK : ∀ x, law (K x))
    (a : X → ℝ) (ha : law a) (s : ℕ) : law (evolve K s a) := by
  induction s with
  | zero => exact ha
  | succ _ ih => exact step_law K hK _ ih

private theorem stationary {X : Type} [Countable X] [DecidableEq X] (q w : X → ℝ)
    (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (z : X) :
    (∑' x, posterior q w x * kernel q w x z) = posterior q w z := by
  calc
    _ = ∑' x, posterior q w z * kernel q w z x :=
      tsum_congr (fun x => detailed_balance q w hq hw x z)
    _ = _ := by simp [tsum_mul_left, (kernel_law q w hq hw z).2.2]

theorem tv_convergence {X : Type} [Countable X] [DecidableEq X]
    (q w initial : X → ℝ) (hq : law q) (hinit : law initial)
    (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (s : ℕ) :
    tv (evolve (kernel q w) s initial) (posterior q w) ≤ (1 - evidence q w) ^ s := by
  let f := posterior q w
  let K := kernel q w
  let E := evidence q w
  have hE : 0 < E ∧ E ≤ 1 := evidence_bounds q w hq hw
  have hf : law f := posterior_law q w hq hw
  have hK (x : X) : law (K x) := kernel_law q w hq hw x
  have ha (n : ℕ) : law (evolve K n initial) := evolve_law K hK initial hinit n
  have geom (n : ℕ) : 0 ≤ (1 - E)^n ∧ (1 - E)^n ≤ 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr hE.2) _, pow_le_one₀ (sub_nonneg.mpr hE.2) (by linarith)⟩
  have hfK (z : X) : Summable (fun x => f x * K x z) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hf.1 x) ((hK x).1 z))
      (fun x => mul_le_of_le_one_right (hf.1 x) (mass_le_one (hK x) z)) hf.2.1
  have lower (n : ℕ) (z : X) : (1 - (1 - E)^n) * f z ≤ evolve K n initial z := by
    induction n generalizing z with
    | zero => simpa [evolve] using hinit.1 z
    | succ n ih =>
        let a := evolve K n initial
        let c := 1 - (1 - E)^n
        let d (x : X) := a x - c * f x
        have hd : Summable d := (ha n).2.1.sub (hf.2.1.mul_left c)
        have hdm : (∑' x, d x) = 1 - c := by
          change (∑' x, (a x - c * f x)) = 1 - c
          have ha' : law a := ha n
          rw [ha'.2.1.tsum_sub (hf.2.1.mul_left c), hf.2.1.tsum_mul_left, ha'.2.2, hf.2.2, mul_one]
        have hs : Summable fun x => a x * K x z := by
          apply Summable.of_nonneg_of_le (fun x => mul_nonneg ((ha n).1 x) ((hK x).1 z))
          · intro x
            exact mul_le_of_le_one_right ((ha n).1 x) (mass_le_one (hK x) z)
          · exact (ha n).2.1
        calc
          _ = (c + (1-c)*E) * f z := by dsimp [c]; rw [pow_succ]; ring
          _ = ∑' x, (c * (f x * K x z) + d x * (E * f z)) := by
            rw [(hfK z |>.mul_left c).tsum_add (hd.mul_right _),
              (hfK z).tsum_mul_left c, hd.tsum_mul_right, hdm,
              stationary q w hq hw z]
            ring
          _ ≤ ∑' x, a x * K x z := by
            refine ((hfK z |>.mul_left c).add (hd.mul_right _)).tsum_le_tsum (fun x => ?_) hs
            have hc : E * f z ≤ K x z := kernel_minorization q w hq hw x z
            calc
              _ ≤ c * (f x * K x z) + d x * K x z :=
                add_le_add_right (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (ih x))) _
              _ = _ := by dsimp [d]; ring
          _ = evolve K (n+1) initial z := rfl
  let a := evolve K s initial
  let v := (1-E)^s
  have hab : Summable (fun x => a x - f x) := (ha s).2.1.sub hf.2.1
  have hfv : Summable (fun x => (2*v) * f x) := hf.2.1.mul_left _
  have upper (x : X) : |a x - f x| ≤ a x - f x + (2*v) * f x := by
    have h := lower s x
    have nn : 0 ≤ v * f x := mul_nonneg (geom s).1 (hf.1 x)
    change (1-v) * f x ≤ a x at h
    rw [abs_le]
    constructor <;> nlinarith
  change (∑' x, |a x - f x|) / 2 ≤ v
  have ht := hab.abs.tsum_le_tsum upper (hab.add hfv)
  rw [hab.tsum_add hfv, (ha s).2.1.tsum_sub hf.2.1, hf.2.1.tsum_mul_left,
      (ha s).2.2, hf.2.2] at ht
  linarith

end StarPivot
