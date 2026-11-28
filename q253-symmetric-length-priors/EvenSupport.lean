module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.PGroup

/-! A power-of-two action moves an even number of coordinates. -/
@[expose] public section
namespace LengthPriors

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Each nontrivial cycle of a prime-power-order permutation has length divisible by the prime. -/
theorem prime_dvd_cycle {p k : ℕ} (hp : p.Prime) {σ : Equiv.Perm E} (h : σ^(p^k) = 1)
    {l : ℕ} (hl : l ∈ σ.cycleType) : p ∣ l := by
  have d := (Equiv.Perm.dvd_of_mem_cycleType hl).trans (orderOf_dvd_of_pow_eq_one h)
  obtain ⟨j,_,e⟩ := (Nat.dvd_prime_pow hp).mp d
  have hj : j ≠ 0 := by
    intro z
    have lt := Equiv.Perm.one_lt_of_mem_cycleType hl
    simp [e,z] at lt
  rw [e]
  exact dvd_pow_self _ hj

theorem even_support_of_two_power {k : ℕ} {σ : Equiv.Perm E} (h : σ^(2^k) = 1) :
    Even σ.support.card := by
  rw [even_iff_two_dvd, ← Equiv.Perm.sum_cycleType]
  exact Multiset.dvd_sum (fun _ hl => prime_dvd_cycle Nat.prime_two h hl)

/-- The 2-group hypothesis can be given on the graph automorphism group before
passing to its (possibly nonfaithful) action on arc coordinates. -/
theorem even_support_of_two_group {G : Type*} [Group G] [MulAction G E]
    (hG : IsPGroup 2 G) (g : G) : Even (MulAction.toPerm g : Equiv.Perm E).support.card := by
  obtain ⟨k,hg⟩ := hG g
  apply even_support_of_two_power (k:=k)
  change (MulAction.toPermHom G E g) ^ (2^k) = 1
  rw [← map_pow,hg,map_one]

/-- After the six- and eight-coordinate cases, the fifth-order estimate applies. -/
theorem support_six_eight_or_ten {G : Type*} [Group G] [MulAction G E]
    (hG : IsPGroup 2 G) (g : G) (six : 6 ≤ (MulAction.toPerm g : Equiv.Perm E).support.card) :
    (MulAction.toPerm g : Equiv.Perm E).support.card = 6 ∨
    (MulAction.toPerm g : Equiv.Perm E).support.card = 8 ∨
    10 ≤ (MulAction.toPerm g : Equiv.Perm E).support.card := by
  obtain ⟨k,hk⟩ := even_support_of_two_group (E:=E) hG g
  omega

end LengthPriors
