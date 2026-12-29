module

public import CoupledQuartets.Ancestry
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {N : Network v} {s : QuartetState v}

def mass (N : Network v) (a : Fin v → Slot) := ∏ x, N.inheritance x (a x)

lemma mass_total (h : valid N) : ∑ a, mass N a = 1 := by
  unfold mass
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun x _ => h.2.2 x

def swapSlot (x : Fin v) (p : (Fin v → Slot) × Slot) : (Fin v → Slot) × Slot :=
  (Function.update p.1 x p.2,p.1 x)

lemma swapSlot_inv (x : Fin v) : Function.Involutive (swapSlot x) := by
  rintro ⟨a,j⟩
  simp [swapSlot]

lemma weight_swap (N : Network v) (x : Fin v) (a : Fin v → Slot) (j : Slot) :
    N.inheritance x j * mass N a =
      N.inheritance x (a x) * mass N (Function.update a x j) := by
  have eq : ∀ k ∈ (Finset.univ.erase x),
      N.inheritance k (Function.update a x j k) = N.inheritance k (a k) := by
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  unfold mass
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase _ (fun k => N.inheritance k (Function.update a x j k)) (Finset.mem_univ x),
      Finset.prod_congr rfl eq,Function.update_self,mul_left_comm]

lemma resample (h : valid N) (x : Fin v) (f : (Fin v → Slot) → ℝ) :
    ∑ a, mass N a * f a =
      ∑ j, N.inheritance x j * ∑ a, mass N a * f (Function.update a x j) := by
  have e : (∑ p : (Fin v → Slot) × Slot,
      N.inheritance x p.2 * (mass N p.1 * f p.1)) =
      ∑ p : (Fin v → Slot) × Slot,
        N.inheritance x p.2 * (mass N p.1 * f (Function.update p.1 x p.2)) := by
    apply Fintype.sum_equiv ((swapSlot_inv x).toPerm (swapSlot x))
    rintro ⟨a,j⟩
    change N.inheritance x j * (mass N a * f a) =
      N.inheritance x (a x) * (mass N (Function.update a x j) *
        f (Function.update (Function.update a x j) x (a x)))
    simp only [Function.update_idem,Function.update_eq_self,← mul_assoc,weight_swap N x a j]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [← Finset.sum_mul,h.2.2,one_mul] at e
  rw [e,Finset.sum_comm]
  simp only [Finset.mul_sum]

lemma switch_weight (N : Network v) (s : QuartetState v) (i : Resolution) :
    switchLaw N s i =
      ∑ a, mass N a * (if switchSplit N a s = i then 1 else 0) := by
  simp [switchLaw,mass,mul_ite]

lemma switch_single (h : valid N) (hz : (latest s).val ≠ 0)
    (hs : (entrants s).card ≤ 1) (i : Resolution) :
    switchLaw N s i =
      ∑ j, N.inheritance (latest s) j * switchLaw N (advance N s (sameSlot s j)) i := by
  rw [switch_weight,resample h (latest s)]
  simp only [split_update N _ s hz hs,switch_weight]

lemma switch_pair (h : valid N) (p : Pair) (hp : entrants s = leaves p) (i : Resolution) :
    switchLaw N s i = if resolution p = i then 1 else 0 := by
  rw [switch_weight]
  simp only [top_pair N _ s p hp,← Finset.sum_mul,mass_total h,one_mul]

end CoupledQuartets
