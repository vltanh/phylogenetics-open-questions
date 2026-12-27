module

public import FixedTierMixing.Path
public import FixedTierMixing.Estimates

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V T : Type*} [Fintype V] [Fintype T]

lemma overlap (S : V → Finset V) (d : ℕ) (size : ∀ x, (S x).card ≤ d)
    (symm : ∀ x y, y ∈ S x → x ∈ S y) (e : V → ℝ) (nonneg : ∀ v, 0 ≤ e v) :
    (∑ x, ∑ y ∈ S x, e y) ≤ (d : ℝ) * ∑ y, e y := by
  have row (x) : ∑ y ∈ S x, e y = ∑ y, if x ∈ S y then e y else 0 := by
    rw [← sum_filter]
    congr 1
    ext y
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,symm x y h⟩,
      fun h => symm y x (mem_filter.mp h).2⟩
  simp_rw [row]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size y) (nonneg y)

lemma inject_sum (J : T → V) (inj : Function.Injective J)
    (e : V → ℝ) (nonneg : ∀ v, 0 ≤ e v) :
    (∑ x, e (J x)) ≤ ∑ y, e y := by
  rw [← sum_image inj.injOn]
  exact sum_le_univ_sum_of_nonneg nonneg

lemma bound_fibers (a : V → T) (d : ℕ)
    (fibers : ∀ t, (univ.filter fun v => a v = t).card ≤ d)
    (f : T → ℝ) (pos : ∀ x, 0 ≤ f x) :
    (∑ x, f (a x)) ≤ (d : ℝ) * ∑ t, f t := by
  rw [← sum_fiberwise univ a,mul_sum]
  refine sum_le_sum fun t _ => ?_
  calc
    _ = ∑ _x ∈ univ.filter (fun v => a v = t), f t :=
      sum_congr rfl fun x h => congrArg f (mem_filter.mp h).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibers t) (pos t)

variable [DecidableEq V] {N : V → Finset V} {P : Kernel V} {μ : V → ℝ} {b : ℝ}
  {d L : ℕ} {J : T → V} {a : V → T}

omit [Fintype T] in
lemma fibers (g : MoveGraph N d) (route : ∀ x, Reach N univ L x (J (a x))) (t : T) :
    (univ.filter fun v => a v = t).card ≤ ballBound d L := by
  refine (card_le_card ?_).trans (degree_ball_bound N d L g.degree (J t))
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact in_ball (reverse_reach g (route x))

/-- `lem:comparison` -/
theorem routed_card {V T : Type*} [Fintype V] [Fintype T]
    (N : V → Finset V) (d L : ℕ) (g : MoveGraph N d) (J : T → V)
    (r : Routes N J L) :
    Fintype.card V ≤ ballBound d L * Fintype.card T := by
  choose a route using r
  have h := bound_fibers a (ballBound d L) (fibers g route) (fun _ => 1) (fun _ => zero_le_one)
  simp at h
  exact_mod_cast h

omit [Fintype T] in
lemma route_sum (g : MoveGraph N d) (p : Reversible P μ) (hb : 0 < b)
    (low : EdgeFloor P μ N b) (route : ∀ x, Reach N univ L x (J (a x))) (f : V → ℝ) :
    b * (∑ x, (f (J (a x)) - f x)^2) ≤
      (L : ℝ) * ballBound d L * energy P μ f := by
  rw [mul_sum,mul_assoc]
  refine le_trans (sum_le_sum fun x _ =>
    localized_path N P μ p b hb low f _ L x _ (reach_ball (route x))) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (overlap (ball N L) _ (degree_ball_bound N d L g.degree)
    (ball_symm g) _ (local_nonneg p f)) (Nat.cast_nonneg _)

end FixedTierMixing.Proof
