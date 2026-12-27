module

public import Unrooted.Defs

@[expose] public section

namespace Unrooted

open scoped BigOperators
noncomputable section

theorem twig_leaves_pos (t : Twig) (h : t.Valid) : 1 ≤ t.leaves := by
  induction t with
  | tip => simp [Twig.leaves]
  | join k children ih =>
    have hk : 2 ≤ k := h.1
    have hs : k ≤ ∑ i, (children i).leaves := by
      calc k = ∑ _i : Fin k, 1 := by simp
           _ ≤ ∑ i, (children i).leaves :=
             Finset.sum_le_sum (fun i _ => ih i (h.2 i))
    change 1 ≤ ∑ i, (children i).leaves
    omega

theorem near_pos (v : View) : 1 ≤ v.near := by
  induction v with
  | cut t => simp [View.near]
  | step k side next ih => simp only [View.near]; omega

theorem far_pos (v : View) (h : v.Valid) : 1 ≤ v.far := by
  induction v with
  | cut t => exact twig_leaves_pos t h
  | step k side next ih => exact ih h.2.2

theorem product_pos (v : View) (h : v.Valid) : 1 ≤ v.product := by
  induction v with
  | cut t => simp [View.product]
  | step k side next ih =>
    have hp := ih h.2.2
    change 1 ≤ (k+1) * next.product
    nlinarith

theorem succ_le_two_pow (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; nlinarith

/-- A path with c focal-side leaves has product at most 2^(c-1), even with polytomies. -/
theorem product_upper (v : View) (h : v.Valid) : v.product ≤ 2^(v.near-1) := by
  induction v with
  | cut t => simp [View.product, View.near]
  | step k side next ih =>
    have hs : k ≤ ∑ i, (side i).leaves := by
      calc k = ∑ _i : Fin k, 1 := by simp
           _ ≤ ∑ i, (side i).leaves :=
             Finset.sum_le_sum (fun i _ => twig_leaves_pos (side i) (h.2.1 i))
    have hp := ih h.2.2
    have hn := near_pos next
    have he : (∑ i, (side i).leaves) + (next.near-1) =
        next.near + (∑ i, (side i).leaves) - 1 := by omega
    change (k+1) * next.product ≤ 2^(next.near + (∑ i, (side i).leaves) - 1)
    calc
      (k+1) * next.product ≤ 2^k * 2^(next.near-1) :=
        Nat.mul_le_mul (succ_le_two_pow k) hp
      _ ≤ 2^(∑ i, (side i).leaves) * 2^(next.near-1) :=
        Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hs)
      _ = _ := by rw [← pow_add, he]

theorem product_lower (v : View) (h : v.Valid) (hc : 2 ≤ v.near) : 2 ≤ v.product := by
  cases v with
  | cut t => simp [View.near] at hc
  | step k side next =>
    have hk := h.1
    have hp := product_pos next h.2.2
    change 2 ≤ (k+1) * next.product
    nlinarith

theorem near_bound (v : View) (h : v.Valid) : v.near ≤ v.taxa-1 := by
  have hf := far_pos v h
  unfold View.taxa
  omega

theorem pa_step (k : ℕ) (side : Fin k → Twig) (next : View) :
    pa (.step k side next) = pa next / (k+1 : ℕ) := by
  simp only [pa, View.product, Nat.cast_mul, div_div]
  congr 1
  ring

theorem star_facts (k : ℕ) (hk : 1 ≤ k) : (Twig.star k).Valid ∧ (Twig.star k).leaves = k := by
  by_cases he : k = 1
  · subst k; simp [Twig.star, Twig.Valid, Twig.leaves]
  · have ht : 2 ≤ k := by omega
    simp [Twig.star, he, Twig.Valid, Twig.leaves, ht]

theorem comb_facts (k : ℕ) (t : Twig) (ht : t.Valid) :
    (comb k t).Valid ∧ (comb k t).near = k+1 ∧
    (comb k t).far = t.leaves ∧ (comb k t).product = 2^k := by
  induction k with
  | zero => simp [comb, View.Valid, View.near, View.far, View.product, ht]
  | succ k ih =>
    rcases ih with ⟨hv, hn, hf, hp⟩
    simp [comb, View.Valid, Twig.Valid, Twig.leaves, View.near, View.far,
      View.product, hv, hn, hf, hp, pow_succ, Nat.mul_comm, Nat.add_assoc]

theorem short_facts (c f : ℕ) (hc : 2 ≤ c) (hf : 1 ≤ f) :
    (shortView c f).Valid ∧ (shortView c f).near = c ∧
    (shortView c f).far = f ∧ (shortView c f).product = 2 := by
  have hcm : 1 ≤ c-1 := by omega
  rcases star_facts (c-1) hcm with ⟨hcv,hcl⟩
  rcases star_facts f hf with ⟨hfv,hfl⟩
  have he : 1+(c-1) = c := by omega
  simp [shortView, View.Valid, View.near, View.far, View.product, hcv, hcl, hfv, hfl, he]

end
end Unrooted
