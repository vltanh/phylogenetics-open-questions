module

public import CoopMinimumFaces.AreaDefs

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces.Area
open Finset
noncomputable section
open scoped Classical

variable {I V T : Type} [Fintype I]
variable {s : Equiv.Perm I} {r : I → V} {p : I → V → ℤ}
variable [Fintype T] {f : T → V × V × V}

lemma switch (P Q : Prop) [Decidable P] [Decidable Q] :
    bit (P ≠ Q) = if P ↔ Q then 0 else 1 := by
  by_cases h : P ↔ Q
  · rw [ite_eq_left h]
    simp [bit, propext h]
  rw [ite_eq_right h, bit, ite_eq_left]
  intro k
  exact h (iff_of_eq k)

set_option maxHeartbeats 1200000 in
lemma lattice (a b c d : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hab : -1 ≤ b-a ∧ b-a ≤ 1) (hcd : -1 ≤ d-c ∧ d-c ≤ 1) :
    2 * (a*d - b*c) ≤ bit ((a = 0) ≠ (c = 0)) +
      bit ((a = b) ≠ (c = d)) + bit ((b = 0) ≠ (d = 0)) := by
  rw [switch, switch, switch]
  have h : ∀ x y z w : Fin 3,
      let m : ℤ := x.val - (1 : ℤ)
      let n : ℤ := y.val - (1 : ℤ)
      let r : ℤ := z.val - (1 : ℤ)
      let t : ℤ := w.val - (1 : ℤ);
      (-1 : ℤ) ≤ n-m ∧ n-m ≤ 1 → -1 ≤ t-r ∧ t-r ≤ 1 →
      2 * (m*t - n*r) ≤ (if m = 0 ↔ r = 0 then 0 else 1) +
        (if m = n ↔ r = t then 0 else 1) + (if n = 0 ↔ t = 0 then 0 else 1) := by
    decide +kernel
  specialize h ⟨(a+1).toNat, by omega⟩ ⟨(b+1).toNat, by omega⟩
    ⟨(c+1).toNat, by omega⟩ ⟨(d+1).toNat, by omega⟩
  have eq (x : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) : ((x+1).toNat : ℤ) - 1 = x := by omega
  simp only [eq a ha, eq b hb, eq c hc, eq d hd] at h
  exact h hab hcd

lemma face_bound (s : Equiv.Perm I) (x y z : V)
    (hxy : step p x y) (hyz : step p y z) (hzx : step p z x) :
    2 * (flux s p x y + flux s p y z + flux s p z x) ≤
    variation s p x y + variation s p y z + variation s p z x := by
  unfold variation changes flux
  simp only [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have ha (k : I) : -1 ≤ p k z - p k x ∧ p k z - p k x ≤ 1 := by
    have := hzx k
    omega
  have hb (k : I) : -1 ≤ p k z - p k x - (p k y - p k x) ∧
      p k z - p k x - (p k y - p k x) ≤ 1 := by
    have := hyz k
    omega
  have h := lattice _ _ _ _ (hxy i) (ha i) (hxy (s i)) (ha (s i)) (hb i) (hb (s i))
  have h1 (k : I) : (p k y - p k x = 0) = (p k x = p k y) := propext (by omega)
  have h2 (k : I) : (p k y - p k x = p k z - p k x) = (p k y = p k z) := propext (by omega)
  simp only [h1, h2, sub_eq_zero] at h
  exact le_trans (le_of_eq (by ring)) h


lemma switches (s : Equiv.Perm I) (P : I → Prop)
    (h : ∀ i j, P i → ¬ P (s i) → P j → ¬ P (s j) → i = j) :
    changes s P ≤ 2 := by
  have eq (i : I) : bit (P i ≠ P (s i)) =
      2 * bit (P i ∧ ¬P (s i)) + bit (P (s i)) - bit (P i) := by
    by_cases a : P i <;> by_cases b : P (s i) <;> simp [a, b, bit]
  have unique : (∑ i, bit (P i ∧ ¬P (s i))) ≤ 1 := by
    by_cases hx : ∃ j, P j ∧ ¬P (s j)
    · obtain ⟨j, g, k⟩ := hx
      have t (i : I) : (P i ∧ ¬P (s i)) = (i = j) := by
        apply propext
        exact ⟨fun e => h i j e.1 e.2 g k, fun e => e.symm ▸ (show P j ∧ ¬P (s j) from ⟨g,k⟩)⟩
      simp only [t, bit, sum_ite_eq', mem_univ, ite_true, le_refl]
    have t (i : I) : ¬ (P i ∧ ¬P (s i)) := fun g => hx ⟨i,g⟩
    simp [bit, t]
  unfold changes
  simp only [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, Equiv.sum_comp s (fun i => bit (P i))]
  omega

lemma side_changes {d : V → V → ℤ} {path : I → V → Set V} (h : Fans s p d path) (x y : V) :
    changes s (fun i => p i x < p i y) ≤ 2 := by
  apply switches
  intro i j a b c e
  by_contra ne
  obtain ⟨k,l,z,hk,hl,xz,yz⟩ := h.meet x y i j ne
  have m : p k x < p k y := by rcases hk with rfl|rfl <;> assumption
  have o : ¬p l x < p l y := by rcases hl with rfl|rfl <;> assumption
  have := h.tight k x z xz
  have := h.tight l y z yz
  have := h.via k y z
  have := h.via l x z
  omega

lemma changes_le (a b c d : ℤ) :
    bit ((a = b) ≠ (c = d)) ≤ bit ((a < b) ≠ (c < d)) + bit ((b < a) ≠ (d < c)) := by
  rw [switch, switch, switch]
  split_ifs <;> omega

lemma edge_bound (h : DiskData s r f p) (x y : V) : variation s p x y ≤ 4 := by
  obtain ⟨_, _, a⟩ := h.geodesics
  have e := add_le_add (side_changes a x y) (side_changes a y x)
  unfold changes at e
  rw [← sum_add_distrib] at e
  exact le_trans (sum_le_sum fun i _ => changes_le (p i x) (p i y) (p (s i) x) (p (s i) y)) e

theorem integral (h : DiskData s r f p) (q : V → V → ℤ)
    (alt : ∀ x y, q x y = -q y x) (cap : ∀ x y, variation s p x y + q x y ≤ 4) :
    2 * area s (fun i j => p i (r j)) + ∑ i, q (r i) (r (s i)) ≤ 12 * (Fintype.card T : ℤ) := by
  let w (x y : V) := 2 * flux s p x y + q x y
  have hw (x y : V) : w x y = -w y x := by
    have e : flux s p x y = - flux s p y x := by
      simp only [flux, ← sum_neg_distrib, neg_sub]
    unfold w
    rw [e, alt x y]
    ring
  have face (t : T) : triangle w (f t) ≤ 12 := by
    obtain ⟨a, b, c⟩ := h.edges t
    have hh := face_bound s _ _ _ a b c
    unfold triangle w
    linarith only [hh, cap (f t).1 (f t).2.1, cap (f t).2.1 (f t).2.2,
      cap (f t).2.2 (f t).1]
  have edges : ∑ i, flux s p (r i) (r (s i)) = area s (fun i j => p i (r j)) := by
    unfold flux area
    rw [sum_comm]
  calc
    _ = ∑ i, w (r i) (r (s i)) := by simp only [w, sum_add_distrib, ← mul_sum, edges]
    _ = ∑ t, triangle w (f t) := (h.boundary w hw).symm
    _ ≤ ∑ _t : T, (12 : ℤ) := sum_le_sum fun t _ => face t
    _ = _ := by simp [mul_comm]

theorem estimate (h : DiskData s r f p) :
    area s (fun i j => p i (r j)) ≤ 6 * (Fintype.card T : ℤ) := by
  have a := integral h (fun _ _ => 0) (by simp) (by simpa using edge_bound h)
  simp only [sum_const_zero, add_zero] at a
  omega

theorem sharpen (h : DiskData s r f p) (hr : Function.Injective r)
    (hs : ∀ i, s (s i) ≠ i) (b : ℤ) (hb : 0 ≤ b)
    (hc : ∀ i, variation s p (r i) (r (s i)) + b ≤ 4) :
    2 * area s (fun i j => p i (r j)) + Fintype.card I * b ≤ 12 * (Fintype.card T : ℤ) := by
  let rim (x y : V) : Prop := ∃ i, r i = x ∧ r (s i) = y
  let q (x y : V) := (if rim x y then b else 0) - (if rim y x then b else 0)
  have alt (x y : V) : q x y = - q y x := by simp [q]
  have cap (x y : V) : variation s p x y + q x y ≤ 4 := by
    by_cases e : rim x y
    · obtain ⟨i, rfl, rfl⟩ := e
      have := hc i
      unfold q
      split_ifs <;> omega
    have := edge_bound h x y
    unfold q
    rw [ite_eq_right e]
    split <;> omega
  have qr (i : I) : q (r i) (r (s i)) = b := by
    have e : rim (r i) (r (s i)) := ⟨i, rfl, rfl⟩
    have ne : ¬ rim (r (s i)) (r i) := by
      rintro ⟨j, a, c⟩
      rw [hr a] at c
      exact hs i (hr c)
    simp [q, e, ne]
  simpa only [qr, sum_const, card_univ, nsmul_eq_mul] using integral h q alt cap

end
end CoopMinimumFaces.Area
