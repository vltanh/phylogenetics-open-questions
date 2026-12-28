module

public import CoopVerify.DualDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {V E D I P : Type} {H : Supply V E} {T : Requests V D I}
  {x y z : V} {p : List E} {c : V → Bool}

lemma delta_triangle (a b d : Bool) : delta a d ≤ delta a b + delta b d := by
  cases a <;> cases b <;> cases d <;> decide

lemma Journey.lower (h : Journey H x p y) (c : V → Bool) :
    delta (c x) (c y) ≤ H.changes c p := by
  induction h with
  | stay => simp [delta]
  | @move x y z e w t _ ih =>
    have eq : H.step c e = delta (c x) (c y) := by
      rcases t with a|a
      · simp [Supply.step,a]
      simp [Supply.step,a,delta,eq_comm]
    exact (delta_triangle _ (c y) _).trans (Nat.add_le_add (le_of_eq eq.symm) ih)

lemma sum_steps [Fintype I] (H : Supply V E) (s : I → V → Bool) (p : List E) :
    price (combined H s) p = ∑ i, H.changes (s i) p := by
  induction p with
  | nil => simp [Supply.changes,price]
  | cons e p ih =>
    change combined H s e + price (combined H s) p =
      ∑ i, (H.step (s i) e + H.changes (s i) p)
    rw [sum_add_distrib,ih,combined]

lemma choose_shortest [Fintype I] (H : Supply V E) (s : I → V → Bool)
    (r : List E) (u : Journey H x p y)
    (all : ∀ i, H.changes (s i) r = delta (s i x) (s i y))
    (best : price (combined H s) p ≤ price (combined H s) r) :
    ∀ i, H.changes (s i) p = delta (s i x) (s i y) := by
  rw [sum_steps,sum_steps] at best
  have le (i : I) (_ : i ∈ univ) : H.changes (s i) r ≤ H.changes (s i) p :=
    (all i).trans_le (u.lower _)
  have t := (sum_eq_sum_iff_of_le le).mp ((sum_le_sum le).antisymm best)
  exact fun i => (t i (mem_univ _)).symm.trans (all i)

lemma combined_bound [Fintype I] (H : Supply V E) (s : I → V → Bool) (e : E) :
    combined H s e ≤ Fintype.card I := by
  simpa [combined] using (sum_le_sum (s := univ) (f := fun i => H.step (s i) e) (g := fun _ => 1)
    (fun i _ => by simp [Supply.step,delta]; split <;> decide))

variable [Fintype E] [DecidableEq E] [Fintype D] [Fintype P]

lemma price_count (w : E → ℕ) (p : List E) :
    ∑ e, List.count e p * w e = price w p := by
  induction p with
  | nil => simp [price]
  | cons e p ih =>
    simp only [List.count_cons,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,beq_iff_eq,
      sum_ite_eq,mem_univ,ite_true,ih]
    simp [price,add_comm]

lemma cost_formula (H : Supply V E) (w : D → ℝ≥0) (r : D → List E) (c : V → Bool) :
    charge H (cost w r) c = ∑ d, w d * (H.changes c (r d) : ℝ≥0) := by
  simp only [charge,cost,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,←Nat.cast_mul,←Nat.cast_sum,price_count]
  rfl

lemma load_formula (H : Supply V E) (m : D → P → ℝ≥0) (r : D → P → List E) (c : V → Bool) :
    charge H (load m r) c = ∑ d, ∑ p, m d p * (H.changes c (r d p) : ℝ≥0) := by
  simp only [charge,load,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  simp_rw [←mul_sum,←Nat.cast_mul,←Nat.cast_sum,price_count]
  rfl

lemma Tight.evaluates {r : D → List E} (h : Tight H T r) (w : D → ℝ≥0) :
    RealizesCuts H T w (cost w r) := by
  intro i
  constructor
  · intro c a
    rw [cost_formula]
    refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ zero_le
    exact Nat.cast_le.mpr ((T.fixed _ _ a d).symm.trans_le ((h.1 d).lower _))
  obtain ⟨c,a,b⟩ := h.2 i
  exact ⟨_,a,by simp only [cost_formula,b,requested]⟩

omit [Fintype D] in
lemma mass_choice {m : D → P → ℝ≥0} {w : D → ℝ≥0}
    (pos : ∀ d, 0 < w d) (full : ∀ d, ∑ p, m d p = w d) :
    ∃ pick : D → P, ∀ d, 0 < m d (pick d) := by
  refine Classical.axiomOfChoice (β := fun _ : D => P) (r := fun d p => 0 < m d p) ?_
  intro d
  by_contra! a
  have zero : ∑ p, m d p = 0 := sum_eq_zero (fun p _ => nonpos_iff_eq_zero.mp (a p))
  exact (pos d).ne ((zero.symm.trans (full d)))

lemma thin {w : D → ℝ≥0} {L : E → ℝ≥0} {m : D → P → ℝ≥0} {r : D → P → List E}
    (full : ∀ d, ∑ p, m d p = w d) (admissible : ∀ e, load m r e ≤ L e)
    (routes : ∀ d p, 0 < m d p → Journey H (T.src d) (r d p) (T.dst d))
    (exactly : RealizesCuts H T w L) (pick : D → P) (sel : ∀ d, 0 < m d (pick d)) :
    Tight H T (fun d => r d (pick d)) := by
  refine ⟨fun d => routes _ _ (sel d),?_⟩
  intro i
  obtain ⟨c,a,z⟩ := (exactly i).2
  have lower (d : D) (p : P) (_ : p ∈ univ) :
      m d p * (T.demand i d : ℝ≥0) ≤ m d p * (H.changes c (r d p) : ℝ≥0) := by
    rcases (zero_le : 0 ≤ m d p).eq_or_lt with eq|pos
    · simp [←eq]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((T.fixed i c a d).symm.trans_le ((routes d p pos).lower _))) pos.le
  have total : charge H (load m r) c ≤ charge H L c :=
    sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (admissible e) zero_le)
  rw [z,load_formula,requested] at total
  have reverse : ∑ d, ∑ p, m d p * (H.changes c (r d p) : ℝ≥0) ≤
      ∑ d, ∑ p, m d p * (T.demand i d : ℝ≥0) := by
    simpa only [←sum_mul,full] using total
  have row := fun d (_ : d ∈ univ) => sum_le_sum (lower d)
  have each := (sum_eq_sum_iff_of_le row).mp ((sum_le_sum row).antisymm reverse)
  refine ⟨c,a,fun d => ?_⟩
  have col := (sum_eq_sum_iff_of_le (lower d)).mp (each d (mem_univ _))
  exact Nat.cast_injective (R := ℝ≥0) (mul_left_cancel₀ (sel d).ne' (col (pick d) (mem_univ _))).symm

omit [Fintype E] in
lemma integral_cost (w : D → ℕ) (r : D → List E) (e : E) :
    cost (fun d => (w d : ℝ≥0)) r e = ((∑ d, w d * List.count e (r d) : ℕ) : ℝ≥0) := by
  simp [cost]

end
end CoopVerify
