module

public import TripletPareto.PackData
public import TripletPareto.Counts

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

theorem pack_zero (G : List Nat) : pack (fun _ => 0) G = 0 := by
  induction G with
  | nil => rfl
  | cons x xs ih => simp [pack,ih]

theorem pack_add (f g : Nat → Nat) (G : List Nat) :
    pack (fun x => f x + g x) G = pack f G + pack g G := by
  induction G with
  | nil => rfl
  | cons x xs ih =>
    simp only [pack,ih,Nat.mul_add]
    omega

theorem pack_scale (k : Nat) (f : Nat → Nat) (G : List Nat) :
    k * pack f G = pack (fun x => k * f x) G := by
  induction G with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [pack,pack,Nat.mul_add,← ih,Nat.mul_left_comm k radix]

theorem pack_sum {X : Type} (xs : List X) (f : X → Nat → Nat) (G : List Nat) :
    (xs.map fun x => pack (f x) G).sum =
    pack (fun z => (xs.map fun x => f x z).sum) G := by
  induction xs with
  | nil => simp [pack_zero]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,pack_add]

theorem packed_exact (G : List Nat) (w : Nat) :
    packedScore G w = pack (fun v => overlapBits v w) G := by
  rw [packedScore]
  unfold overlapBits
  rw [← pack_sum (List.range 60) (fun i v => entry i v * entry i w)]
  apply congrArg List.sum
  refine List.map_congr_left fun i _ => ?_
  rw [column,Nat.mul_comm,pack_scale]
  simp only [Nat.mul_comm]

theorem blend_exact (G : List Nat) (L : Mixture) :
    blend L (packedScore G) = pack (fun v => blend L (overlapBits v)) G := by
  unfold blend
  rw [← pack_sum L (fun z v => z.2 * overlapBits v z.1)]
  apply congrArg List.sum
  refine List.map_congr_left fun z _ => ?_
  rw [packed_exact,pack_scale]

theorem digit_comparison (G : List Nat) (f g : Nat → Nat)
    (b : ∀ z, f z < radix) (c : ∀ z, g z < radix)
    (h : digitsLE G.length (pack f G) (pack g G) = true) :
    ∀ z ∈ G, f z ≤ g z := by
  induction G with
  | nil => simp
  | cons a G ih =>
    have p : 0 < radix := by decide
    rw [List.length_cons,pack,pack,digitsLE,Bool.and_eq_true,decide_eq_true_eq,
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (b _),
      Nat.mod_eq_of_lt (c _),Nat.add_mul_div_left _ _ p,Nat.add_mul_div_left _ _ p,
      Nat.div_eq_of_lt (b _),Nat.div_eq_of_lt (c _),Nat.zero_add,Nat.zero_add] at h
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact h.1
    exact ih h.2 _ m

theorem entry_bound (v w : Nat) : overlapBits v w ≤ 60 := by
  have e : ∀ i, entry i v * entry i w ≤ 1 := by
    intro i
    unfold entry
    split <;> split <;> decide
  have b := list_sum_le (List.range 60) _ (fun _ => 1) (fun i _ => e i)
  exact Nat.le_trans b (by decide +kernel)

theorem blend_bound (v : Nat) (L : Mixture) :
    blend L (overlapBits v) ≤ mass L * 60 := by
  induction L with
  | nil => simp [blend]
  | cons z L ih =>
    unfold mass blend at *
    simp only [List.map_cons,List.sum_cons,Nat.mul_one,Nat.add_mul] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left z.2 (entry_bound v z.1)) ih

theorem margin_le (M : Mask) (w : Nat) : margin M w ≤ 1 := by
  unfold margin
  split <;> decide

theorem mix_dominates (M : Mask) (w : Nat) (L : Mixture) (h : checkedMix M w L = true) :
    0 < mass L ∧ (∀ z ∈ L, z.1 ∈ ballots M) ∧
    ∀ v ∈ ballots M, mass L * overlapBits v w + margin M w ≤ blend L (overlapBits v) := by
  simp only [checkedMix,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨p,u⟩,m⟩,e⟩ := h
  refine ⟨p,m,?_⟩
  rw [packed_exact,pack_scale,← pack_add,blend_exact] at e
  exact digit_comparison _ _ _
    (fun v => Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_left (mass L) (entry_bound v w)) (margin_le M w)) u)
    (fun v => Nat.lt_of_le_of_lt (blend_bound v L) (by omega)) e

end
end TripletPareto
