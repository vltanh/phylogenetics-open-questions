module

public import FixedTierMixing.ProductDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {m : ℕ} {A : Fin m → Type*}

abbrev CodePair (A : Fin m → Type*) := Codes A × Codes A

def exchange (pick : Fin m → Bool) (p : CodePair A) : CodePair A :=
  (fun j => if pick j then p.2 j else p.1 j, fun j => if pick j then p.1 j else p.2 j)

lemma twice (pick : Fin m → Bool) (p : CodePair A) : exchange pick (exchange pick p) = p := by
  apply Prod.ext <;> funext j <;> cases h : pick j <;> simp [exchange,h]

def swapAt (i : Fin m) : CodePair A → CodePair A := exchange fun j => decide (j = i)

def mix (l : ℕ) (p : CodePair A) : Codes A :=
  (exchange (fun j => decide (j.val < l)) p).1

lemma mix_swap (i : Fin m) (p : CodePair A) :
    mix i.val (swapAt i p) = mix (i.val+1) p := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mix,swapAt,exchange]
  have hlt : j < i ↔ j ≤ i := by omega
  simp [mix,swapAt,exchange,h,hlt]

lemma swap_first (i : Fin m) (p : CodePair A) : OneEdit p.1 (swapAt i p).1 := by
  exact ⟨i,fun j h => by simp [swapAt,exchange,h]⟩

lemma mix_one (i : Fin m) (p : CodePair A) :
    OneEdit (mix i.val p) (mix (i.val+1) p) := by
  refine ⟨i,fun j h => ?_⟩
  have hlt : j < i ↔ j ≤ i := by omega
  simp [mix,exchange,hlt]

variable [∀ i, Fintype (A i)]

lemma reindex_exchange (pick : Fin m → Bool) (g : CodePair A → ℝ) :
    ∑ p, g (exchange pick p) = ∑ p, g p :=
  Equiv.sum_comp ⟨_,exchange pick,twice pick,twice pick⟩ g

lemma mix_sum (e : Codes A → ℝ) (l : ℕ) :
    ∑ p : CodePair A, e (mix l p) = ∑ p : CodePair A, e p.1 :=
  reindex_exchange (fun j => decide (j.val < l)) (fun p => e p.1)

def displacement (b : ℝ) (f : Codes A → ℝ) (l : ℕ) (p : CodePair A) : ℝ :=
  b * (f p.1 - f (mix l p))^2

lemma swap_sum (g : CodePair A → ℝ) (i : Fin m) :
    (∑ p, g (swapAt i p)) = ∑ p, g p := reindex_exchange _ g

lemma rect (b a d u v : ℝ) (hb : 0 ≤ b) :
    b*(a-v)^2 + b*(d-u)^2 ≤ b*(a-u)^2 + b*(d-v)^2 + b*(a-d)^2 + b*(u-v)^2 := by
  nlinarith only [mul_nonneg hb (sq_nonneg (a+v-d-u))]

omit [∀ i, Fintype (A i)] in
lemma exchange_bound (b : ℝ) (hb : 0 ≤ b) (f e : Codes A → ℝ)
    (edge : ∀ x y, OneEdit x y → b * (f x - f y)^2 ≤ e x + e y)
    (i : Fin m) (p : CodePair A) :
    displacement b f (i.val+1) p + displacement b f (i.val+1) (swapAt i p) ≤
      displacement b f i.val p + displacement b f i.val (swapAt i p) +
      (e p.1 + e (swapAt i p).1) + (e (mix i.val p) + e (mix (i.val+1) p)) := by
  have hs : mix (i.val+1) (swapAt i p) = mix i.val p := by
    rw [← mix_swap,show swapAt i (swapAt i p) = p from twice _ _]
  unfold displacement
  rw [hs,mix_swap]
  exact (rect _ _ _ _ _ hb).trans (add_le_add (add_le_add le_rfl
    (edge _ _ (swap_first i p))) (edge _ _ (mix_one i p)))

end FixedTierMixing.Proof
