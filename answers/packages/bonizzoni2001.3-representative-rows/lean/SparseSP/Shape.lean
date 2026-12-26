module
public import SparseSP.Approx
@[expose] public noncomputable section
namespace SparseSP
open Finset

theorem gap_period {A : Type} (x : ℕ → A) (a b r : ℕ)
    (long : a+2*r+1 ≤ b)
    (empty : ∀ i, a ≤ i → i+2*r+1 ≤ b → ¬ Marker x i (i+2*r+1) r) :
    ∃ p, 0 < p ∧ p ≤ r ∧ Rep x a b p := by
  classical
  let t := b - (a+2*r+1)
  have eq : b = a+t+2*r+1 := by omega
  have localP (j : ℕ) : ∃ p, j ≤ t →
      Least x (a+j) (a+j+2*r+1) p ∧ p ≤ r := by
    by_cases le : j ≤ t
    · have ne := empty (a+j) (by omega) (by omega)
      unfold Marker at ne
      push Not at ne
      let P := fun p => 0 < p ∧ p ≤ r ∧ Rep x (a+j) (a+j+2*r+1) p
      have ex : ∃ p, P p := ne
      obtain ⟨pos,small,per⟩ := Nat.find_spec ex
      refine ⟨Nat.find ex,fun _ => ⟨⟨pos,per,?_⟩,small⟩⟩
      intro q hq hp
      rcases le_total q r with h | h
      · exact Nat.find_min' ex ⟨hq,h,hp⟩
      exact small.trans h
    · exact ⟨0,fun e => False.elim (le e)⟩
  choose f hf using localP
  have h0 := hf 0 (Nat.zero_le t)
  have rep := (run_period x a t r f (fun i hi => (hf i hi).1)
    (fun i hi => (hf i hi).2)).1
  exact ⟨f 0,h0.1.1,h0.2,eq.symm ▸ rep⟩

theorem slice {A : Type} (x : ℕ → A) (a b p u : ℕ)
    (per : Rep x a b p) (s : List A) (lo : a ≤ u) (hi : u+s.length ≤ b)
    (readAt : ∀ i (h : i < s.length), s[i] = x (u+i)) : Periodic s p := by
  intro i h hp
  rw [readAt i h,readAt (i+p) hp,← Nat.add_assoc]
  exact per (u+i) (by omega) (by omega)

theorem band (cur ref t b : ℕ) (l : t ≤ cur+b) (u : cur ≤ t+b)
    (l' : t ≤ ref+b) (u' : ref ≤ t+b) : cur ≤ ref+2*b ∧ ref ≤ cur+2*b := by omega

theorem positions (a b r t p first last left right : ℕ)
    (per : p ≤ r) (few : first+last ≤ t)
    (bounds : left = a+r+p*first ∧ right+p*last + (b-2*r-a)%p = b-r)
    (pos : 0 < p) :
    left ≤ a+r+r*t ∧ b ≤ right+2*r+r*t := by
  have x := Nat.mul_le_mul per (show first ≤ t by omega)
  have y := Nat.mul_le_mul per (show last ≤ t by omega)
  have z := Nat.mod_lt (b-2*r-a) pos
  omega

theorem outliers {I : Type} [Fintype I] (cost : I → ℝ) (bad : Finset I)
    (k B h : ℝ) (hk : 0 < B) (non : ∀ i, 0 ≤ cost i)
    (spend : ∀ i ∈ bad, B ≤ cost i) (total : ∑ i, cost i ≤ h*k*B) :
    (bad.card : ℝ) ≤ h*k := by
  have all : ∑ i ∈ bad, B ≤ ∑ i, cost i :=
    (sum_le_sum spend).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => non i))
  rw [sum_const,nsmul_eq_mul] at all
  exact le_of_mul_le_mul_right (all.trans total) hk

theorem guess (w opt k s h : ℝ) (pos : 0 < k)
    (cost : k*opt ≤ 2*(k-1)*w) (dist : 0 ≤ w)
    (bound : k*s ≤ 10*opt) (total : ℕ)
    (units : (total:ℝ)*(h*k) ≤ s) :
    (total:ℝ)*h*k^2 ≤ 20*w := by
  have le : opt ≤ 2*w := le_of_mul_le_mul_left (by linarith) pos
  linarith [mul_le_mul_of_nonneg_left units pos.le]

end SparseSP
