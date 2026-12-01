module
public import WatermanScan.Defs
@[expose] public noncomputable section
namespace WatermanScan

def squares (xs : List ℕ) : ℤ := (xs.map (fun d : ℕ => (d:ℤ)^2)).sum

theorem squares_nonneg (xs : List ℕ) : 0 ≤ squares xs := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
  exact sq_nonneg _

theorem squares_le_sum_square (xs : List ℕ) : squares xs ≤ (xs.sum:ℤ)^2 := by
  induction xs with
  | nil => simp [squares]
  | cons d xs ih =>
    simp only [squares,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    have pos := mul_nonneg (Nat.cast_nonneg (α := ℤ) d) (Nat.cast_nonneg (α := ℤ) xs.sum)
    nlinarith

theorem gap_sum (m : ℕ) (xs : List ℕ) (positive : ∀ d ∈ xs, 0 < d) :
    (xs.map (gap m)).sum = opener m*xs.length+slope m*(xs.sum:ℤ)-squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons d xs ih =>
    have dpos := positive d (by simp)
    have rest : ∀ e ∈ xs, 0 < e := fun e he => positive e (by simp [he])
    have d0 : d ≠ 0 := by omega
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [ih rest]
    simp only [gap,if_neg d0,squares,List.map_cons,List.sum_cons]
    ring

theorem indicator_sum (xs : List ℕ) (p : ℕ → Bool) :
    (xs.map (fun d => if p d then (1:ℤ) else 0)).sum = (xs.countP p:ℤ) := by
  induction xs with
  | nil => simp
  | cons d xs ih => cases hp : p d <;> simp [hp,ih,add_comm]

end WatermanScan
