module

public import FixedTierMixing.Congestion

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
  {N : V → Finset V} {P : Kernel V} {μ : V → ℝ} {b : ℝ}
  {J : T → V} {K U : Kernel T} {shape : T → Finset T} {B : ℕ} {α : ℝ}

lemma entry_le (p : Markov K) (x y : T) : K x y ≤ 1 := by
  rw [← p.rows x]
  exact single_le_sum (fun z _ => p.pos x z) (mem_univ y)

lemma direct_row (p : Reversible P μ) (low : EdgeFloor P μ N b)
    (k : Markov K) (lift : TreeLift N J K U shape B α) (f : V → ℝ) (x : T) :
    (∑ y, b * (K x y - U x y) * (f (J y) - f (J x))^2) ≤ localEnergy P μ f (J x) := by
  let e := fun v => μ (J x) * P (J x) v * (f v - f (J x))^2
  have pos (v) : 0 ≤ e v := mul_nonneg (mul_nonneg (p.full _).le (p.pos _ _)) (sq_nonneg _)
  refine le_trans ?_ (inject_sum J lift.inject e pos)
  apply sum_le_sum
  intro y _
  rcases eq_or_ne x y with rfl|ne
  · simp [e]
  rcases (lift.below x y).eq_or_lt with eq|lt
  · rw [eq,sub_self,mul_zero,zero_mul]
    exact pos _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have lo := low _ _ (lift.direct x y ne lt)
  exact (mul_le_mul lo (show K x y - U x y ≤ 1 by
      linarith [entry_le k x y,lift.nonnegative x y]) (sub_nonneg.mpr lt.le)
    (mul_nonneg (p.full _).le (p.pos _ _))).trans (mul_one _).le

lemma star_row (p : Reversible P μ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (lift : TreeLift N J K U shape B α) (f : V → ℝ) (x : T) :
    (∑ y, U x y * (b * (f (J y) - f (J x))^2)) ≤
      α * B * ∑ u ∈ shape x, localEnergy P μ f (J u) := by
  let E := (B : ℝ) * ∑ u ∈ (shape x).image J, localEnergy P μ f u
  have pos : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => local_nonneg p f _)
  rw [mul_assoc,← sum_image (f:=localEnergy P μ f) lift.inject.injOn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lift.root x) pos)
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rcases (lift.nonnegative x y).eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (localized_path N P μ p b hb low f _ _ _ _
    (lift.transport x y hp)) hp.le

lemma lift_row (p : Reversible P μ) (hb : 0 < b) (low : EdgeFloor P μ N b)
    (k : Markov K) (lift : TreeLift N J K U shape B α) (f : V → ℝ) (x : T) :
    b * localEnergy K (unitMass T) (f ∘ J) x ≤
      localEnergy P μ f (J x) + α * B * ∑ u ∈ shape x, localEnergy P μ f (J u) := by
  refine le_trans (le_of_eq ?_) (add_le_add (direct_row p low k lift f x)
    (star_row p hb low lift f x))
  rw [localEnergy,mul_sum,← sum_add_distrib]
  simp only [unitMass,Function.comp_apply]
  exact sum_congr rfl fun _ _ => by ring

/-- `lem:tree` -/
theorem tree_comparison {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b : ℝ) (hb : 0 < b) (low : EdgeFloor P μ N b) (J : T → V)
    (K U : Kernel T) (k : Markov K) (shape : T → Finset T) (B : ℕ)
    (α : ℝ) (ha : 0 ≤ α) (lift : TreeLift N J K U shape B α) (f : V → ℝ) :
    b * energy K (unitMass T) (f ∘ J) ≤ (1 + α * (B : ℝ)^2) * energy P μ f := by
  rw [energy,mul_sum]
  refine le_trans (sum_le_sum fun x _ => lift_row p hb low k lift f x) ?_
  rw [sum_add_distrib,← mul_sum]
  have h := overlap shape B lift.size lift.share (fun x => localEnergy P μ f (J x))
    (fun _ => local_nonneg p f _)
  have he : (∑ x, localEnergy P μ f (J x)) ≤ energy P μ f :=
    inject_sum J lift.inject _ (local_nonneg p f)
  have he' := h.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg B))
  exact (add_le_add he (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ α * B))).trans
    (by apply le_of_eq; ring)

end FixedTierMixing.Proof
