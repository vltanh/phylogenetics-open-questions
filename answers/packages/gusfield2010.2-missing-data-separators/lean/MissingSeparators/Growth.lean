module

public import MissingSeparators.Blocks
public import MissingSeparators.CrossCount
public import MissingSeparators.Star

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical
variable {n : ℕ} {f g : Fin n → Bool} {S T : Set (Vertex n)}

/-- `lem:size` The same-character separators occur in the general enumeration. -/
theorem matrix_listed (hn : 1 ≤ n) :
    monoFamily n ⊆ listed (@matrix n) := by
  intro U h
  rw [enumeration_iff]
  obtain ⟨l,m⟩ := (mono_family hn U).mp h
  exact ⟨⟨mono_small hn U h,l⟩,(Column.source,false),(Column.source,true),
    both_states_observed _ _,both_states_observed _ _,m⟩

/-- `lem:size` The full list has at least the size of the same-character family. -/
theorem output_size (hn : 1 ≤ n) :
    2 ^ n + 1 ≤ (listed (@matrix n)).card := by
  rw [← mono_size n]
  exact card_le_card (matrix_listed hn)

/-- `lem:growth` An explicit threshold makes a power of two exceed a fixed monomial. -/
theorem powers_win (a d n : ℕ) (big : (d+1)*(a*(d+1)^d) ≤ n) :
    a * (n+1)^d < 2^n := by
  let q := n / (d+1)
  have h : a*(d+1)^d ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [Nat.mul_comm];exact big)
  have e : n+1 ≤ (d+1)*(q+1) := by
    have eq : n % (d+1) + (d+1)*q = n := Nat.mod_add_div _ _
    have lt := Nat.mod_lt n (show 0 < d + 1 by omega)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have j : (d+1)*q ≤ n := Nat.mul_div_le _ _
  have left : a*(d+1)^d < 2^q := h.trans_lt Nat.lt_two_pow_self
  have t : q+1 ≤ 2^q := Nat.lt_two_pow_self
  calc
    _ ≤ a * ((d+1)*(q+1))^d := Nat.mul_le_mul_left a (Nat.pow_le_pow_left e d)
    _ = (a*(d+1)^d)*(q+1)^d := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ (a*(d+1)^d)*(2^q)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t d)
    _ < (2^q)*(2^q)^d := Nat.mul_lt_mul_of_pos_right left (Nat.pow_pos (Nat.two_pow_pos _))
    _ = 2^((d+1)*q) := by
      rw [Nat.mul_comm (d+1) q,Nat.pow_mul,Nat.pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) j

/-- `thm:obstruction` Every fixed polynomial order in the branch count is exceeded eventually. -/
theorem obstruction (a d : ℕ) :
    ∃ N, ∀ n ≥ N, a * (n+1)^d < (listed (@matrix n)).card := by
  refine ⟨(d+1)*(a*(d+1)^d)+1,fun n hn => ?_⟩
  exact (powers_win a d n (by omega)).trans (lt_of_lt_of_le (Nat.lt_succ_self _)
    (output_size (by omega)))

/-- `thm:obstruction` The list exceeds every constant multiple of the complete-data bound. -/
theorem no_complete_bound (a : ℕ) :
    ∃ N, ∀ n ≥ N, a * completeBound n < (listed (@matrix n)).card := by
  obtain ⟨N,h⟩ := obstruction (a*80) 3
  refine ⟨N,fun n hn => lt_of_le_of_lt ?_ (h n hn)⟩
  rw [completeBound,row_card,column_card,Nat.mul_assoc a]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 2^2 * (5*(n+1)) * (2*(n+1))^2 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
    _ = 80*(n+1)^3 := by
      rw [Nat.mul_pow,Nat.mul_comm 5 (n+1),←Nat.mul_assoc,
        show 80 = 2^2*5*2^2 by decide,show 3 = 2+1 by decide,Nat.pow_succ (n+1) 2]
      ac_rfl

end MissingSeparators
