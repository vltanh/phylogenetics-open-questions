module
public import EwensEntropy.Main
import Mathlib.Tactic
public section
namespace EwensEntropy

private noncomputable def tally (k n : ℕ) (P : ℕ → Prop) : ℚ := by
  classical
  exact ∑ xs ∈ counts k n, if P (key xs) then weight xs else 0

private theorem tally_step (k n : ℕ) (P : ℕ → Prop) :
    tally (k+1) n P = ∑ j ∈ Finset.range n, ((j+1:ℕ):ℚ)⁻¹ *
      tally k (n-(j+1)) (fun a => P ((j+1)^(j+1)*a)) := by
  classical
  unfold tally
  rw [counts, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_image (fun x _ y _ eq => List.cons.inj eq |>.2), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro xs _
    change (if P ((j+1)^(j+1)*key xs) then ((j+1:ℕ):ℚ)⁻¹ * weight xs else 0) = _
    split <;> simp_all
  · intro a _ b _ h
    apply Finset.disjoint_left.mpr
    intro xs ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,e⟩ := Finset.mem_image.mp hb
    exact h (by have := (List.cons.inj e).1; omega)

theorem exact_normalizer (k n : ℕ) : normalizer k n = total k n := by
  have equivalent (k n : ℕ) : tally k n (fun _ => True) = total k n := by
    classical
    simp [tally,total]
  induction k generalizing n with
  | zero => by_cases he : n=0 <;> simp [normalizer,total,counts,weight,he]
  | succ k ih =>
    rw [normalizer,←equivalent,tally_step]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih,equivalent]

private theorem atom_tally (k n h : ℕ) : atom k n h = tally k n (fun a => a=h) := by
  classical
  induction k generalizing n h with
  | zero => by_cases he : n=0 <;> simp [atom, tally, counts, he, key, weight, eq_comm]
  | succ k ih =>
    rw [atom,tally_step]
    apply Finset.sum_congr rfl
    intro j _
    let p := (j+1)^(j+1)
    change (if p ∣ h then _ else _) = _ * tally _ _ (fun a => p*a=h)
    have hp : 0<p := pow_pos (by omega) _
    by_cases hd : p ∣ h
    · rw [ite_eq_left hd,ih]
      congr 2
      funext a
      obtain ⟨z,rfl⟩ := hd
      change (a = p*z/p) = (p*a=p*z)
      simp [hp.ne']
    · rw [ite_eq_right hd]
      unfold tally
      have bad (xs : List ℕ) : p*key xs ≠ h := fun eq => hd ⟨_,eq.symm⟩
      simp [bad]

private theorem cumulative_tally (k n h : ℕ) : cumulative k n h = tally k n (fun a => a≤h) := by
  classical
  induction k generalizing n h with
  | zero => by_cases he : n=0 <;> simp [cumulative, tally, counts, he,key,weight]
  | succ k ih =>
    rw [cumulative,tally_step]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    congr 2
    funext a
    apply propext
    rw [Nat.le_div_iff_mul_le (pow_pos (by omega) _),Nat.mul_comm]

private theorem probability_as {k n : ℕ} (P : List ℕ → Prop) (Q : ℕ → Prop)
    (he : ∀ xs ∈ counts k n, P xs ↔ Q (key xs)) :
    probability k n P = tally k n Q/total k n := by
  classical
  unfold probability tally
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro xs hx
  simp only [he xs hx]

theorem exact_mass {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    probability k n (fun ys => entropy n ys = entropy n xs) = atom k n (key xs)/normalizer k n := by
  rw [atom_tally,exact_normalizer]
  apply probability_as
  intro ys hy
  rw [le_antisymm_iff,le_antisymm_iff, key_tail hn hx hy, key_tail hn hy hx]
  tauto

theorem upper_tail {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    probability k n (fun ys => entropy n xs ≤ entropy n ys) = cumulative k n (key xs)/normalizer k n := by
  rw [cumulative_tally,exact_normalizer]
  exact probability_as _ _ fun ys hy => key_tail hn hy hx

theorem lower_tail {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    probability k n (fun ys => entropy n ys ≤ entropy n xs) =
      (normalizer k n-cumulative k n (key xs-1))/normalizer k n := by
  classical
  rw [exact_normalizer,cumulative_tally,probability_as _ (fun h => key xs ≤ h) (fun ys hy => key_tail hn hx hy)]
  congr 1
  unfold total tally
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ys _
  have hp := key_pos xs
  by_cases he : key xs ≤ key ys
  · simp [he,show ¬key ys ≤ key xs-1 by omega]
  · simp [he,show key ys ≤ key xs-1 by omega]

end EwensEntropy
