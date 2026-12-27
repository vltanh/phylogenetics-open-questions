module

public import CoopMinimumFaces.Area
public import CoopMinimumFaces.AreaMonotone
import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces.Area
open Finset
noncomputable section
open scoped Classical

variable {I V T : Type} [Fintype I]
variable {s : Equiv.Perm I} {r : I → V} {p : I → V → ℤ}
variable [Fintype T] {f : T → V × V × V}

lemma adjacent {n : ℕ} (h : 3 ≤ n) (j : Fin n) :
    (finRotate n j).val = if j.val + 1 = n then 0 else j.val + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [coe_finRotate]
    simp [Fin.ext_iff]

lemma prior {n : ℕ} (h : 3 ≤ n) (j : Fin n) :
    ((finRotate n).symm j).val = if j.val = 0 then n-1 else j.val - 1 := by
  have e := adjacent h ((finRotate n).symm j)
  rw [Equiv.apply_symm_apply] at e
  split_ifs at * <;> omega

lemma midpoint {n : ℕ} (h : 3 ≤ n) (j : Fin n) :
    bit (arc j = arc (finRotate n j)) =
    if j = (⟨n/2, by omega⟩ : Fin n) then parity n else 0 := by
  unfold arc bit parity
  rw [adjacent h j]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

lemma square {n : ℕ} (h : 3 ≤ n) (j : Fin n) :
    (arc (finRotate n j) - arc ((finRotate n).symm j)) ^ 2 =
    4 - (if j = (⟨0, by omega⟩ : Fin n) then 4 else 0) -
    (if j = (⟨n/2, by omega⟩ : Fin n) then 4 - parity n else 0) -
    (if j = (⟨(n+1)/2, by omega⟩ : Fin n) then 3 * parity n else 0) := by
  let d := arc (finRotate n j) - arc ((finRotate n).symm j)
  have e : (d = 0 ∧ (j.val = 0 ∨ 2 * j.val = n)) ∨
      ((d = 1 ∨ d = -1) ∧ (2 * j.val = n + 1 ∨ 2 * j.val + 1 = n)) ∨
      ((d = 2 ∨ d = -2) ∧ j.val ≠ 0 ∧ (2 * j.val + 1 < n ∨ n + 1 < 2 * j.val)) := by
    unfold d arc
    rw [adjacent h, prior h]
    split_ifs <;> omega
  change d ^ 2 = _
  simp only [Fin.ext_iff, parity]
  rcases e with ⟨a, g⟩ | ⟨a|a, g⟩ | ⟨a|a, g⟩ <;>
    rw [a] <;> norm_num <;> split_ifs <;> omega

lemma squares {n : ℕ} (h : 3 ≤ n) :
    ∑ j : Fin n, (arc (finRotate n j) - arc ((finRotate n).symm j)) ^ 2 =
    4 * (n : ℤ) - 8 - 2 * parity n := by
  simp only [square h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma row_square (s : Equiv.Perm I) (u : I → ℤ) :
    2 * ∑ j, (u j * u j - u (s j) * u (s.symm j)) =
    ∑ j, (u (s j) - u (s.symm j)) ^ 2 := by
  have t (a b : ℤ) : (a-b)^2 = a*a + b*b - 2*(a*b) := by ring
  simp only [t, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [Equiv.sum_comp s (fun j => u j * u j), Equiv.sum_comp s.symm (fun j => u j * u j)]
  ring

theorem cycle_area {n : ℕ} {D : I → I → ℤ} (h : IsCycle s D n) :
    area s D = (n : ℤ) * (2 * n - 4 - parity n) := by
  have row (i : I) :
      ∑ j, (D i j * D (s i) (s j) - D i (s j) * D (s i) j) =
      2 * (n : ℤ) - 4 - parity n := by
    obtain ⟨c, hc⟩ := h.row i
    have a (j : I) : D (s i) j = D i (s.symm j) := by
      simpa only [Equiv.apply_symm_apply] using h.rotate i (s.symm j)
    have b (j : I) : c (s.symm j) = (finRotate n).symm (c j) := by
      apply (finRotate n).injective
      rw [← (hc _).1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have rot (j : I) : D (s i) (s j) = D i j := h.rotate i j
    simp only [rot, a]
    have q := row_square s (D i)
    have g : ∑ j, (D i (s j) - D i (s.symm j)) ^ 2 =
        4 * (n : ℤ) - 8 - 2 * parity n := by
      rw [← squares h.size, ← Equiv.sum_comp c]
      refine sum_congr rfl fun j _ => ?_
      rw [(hc _).2, (hc _).2, (hc j).1, b]
    omega
  unfold area
  simp only [row, sum_const, card_univ, nsmul_eq_mul, h.card]

lemma few_ties {n : ℕ} {D : I → I → ℤ} (h : IsCycle s D n) (i : I) :
    ∑ j, bit (D j i = D j (s i)) = parity n := by
  obtain ⟨c, hc⟩ := h.row i
  have e (j : I) : D (s i) (s j) = D i j := h.rotate i j
  rw [← Equiv.sum_comp s]
  have eq (j : I) : bit (D (s j) i = D (s j) (s i)) =
      bit (arc (c j) = arc (finRotate n (c j))) := by
    rw [h.symm (s j) i, h.symm (s j) (s i), e j, (hc _).2, (hc _).2, (hc j).1, show (arc (finRotate n (c j)) = arc (c j)) = (arc (c j) = arc (finRotate n (c j))) by exact propext eq_comm]
  simp only [eq]
  rw [Equiv.sum_comp c (fun j => bit (arc j = arc (finRotate n j)))]
  simp only [midpoint h.size, sum_ite_eq', mem_univ, ite_true]

lemma variation_of_one (s : Equiv.Perm I) (P : I → Prop) :
    changes s P ≤ 2 * ∑ j, bit (P j) := by
  have t (j : I) : bit (P j ≠ P (s j)) ≤ bit (P j) + bit (P (s j)) := by
    by_cases a : P j <;> by_cases b : P (s j) <;> simp [a, b, bit]
  apply le_trans (sum_le_sum fun j _ => t j)
  rw [sum_add_distrib, Equiv.sum_comp s (fun j => bit (P j))]
  omega

theorem disk_bound {n : ℕ} (h : DiskData s r f p)
    (g : IsCycle s (fun i j => p i (r j)) n) (hr : Function.Injective r)
    (hs : ∀ i, s (s i) ≠ i) :
    (n : ℤ) * (n - 1 - parity n) ≤ 3 * (Fintype.card T : ℤ) := by
  have cap (i : I) : variation s p (r i) (r (s i)) + (4 - 2 * parity n) ≤ 4 := by
    have l := variation_of_one s (fun j => p j (r i) = p j (r (s i)))
    rw [few_ties g i] at l
    unfold variation
    omega
  have h' := sharpen h hr hs _ (by unfold parity; omega) cap
  rw [g.card, cycle_area g] at h'
  linarith only [h']

theorem interior_bound {n : ℕ} (h : DiskData s r f p)
    (g : IsCycle s (fun i j => p i (r j)) n) (hr : Function.Injective r)
    (hs : ∀ i, s (s i) ≠ i) (k : ℕ) (euler : Fintype.card T + 2 = 2 * k + n) :
    (n : ℤ)^2 - (4 + parity n) * n + 6 ≤ 6 * (k : ℤ) := by
  have e : (Fintype.card T : ℤ) + 2 = 2 * k + n := by omega
  linarith only [e, disk_bound h g hr hs]

theorem support_bound (h : DiskData s r f p) (B : I → I → ℤ)
    (ha : regular s (fun i j => p i (r j))) (hb : regular s B)
    (hl : ∀ i j, B i j ≤ p i (r j)) (hd : ∀ i, B i i = p i (r i))
    (hr : ∀ i, B i (s i) = p i (r (s i))) (hl' : ∀ i, B (s i) i = p (s i) (r i)) :
    area s B ≤ 6 * (Fintype.card T : ℤ) :=
  le_trans (monotone ha hb hl hd hr hl') (estimate h)

end
end CoopMinimumFaces.Area
